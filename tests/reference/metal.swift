// Run only against the checked fixtures emitted by tests/metal.sh.
import Foundation
import Metal

enum Failure: Error {
    case unavailable, missing(String), dispatch, wrongResult(String, Int)
}

guard let device = MTLCreateSystemDefaultDevice(), let queue = device.makeCommandQueue() else {
    throw Failure.unavailable
}
print("Metal: \(device.name)")
print("System: \(ProcessInfo.processInfo.operatingSystemVersionString)")

func run(_ library: MTLLibrary, _ name: String, _ input: [Int32], _ expected: [Int32]) throws {
    guard let function = library.makeFunction(name: name) else { throw Failure.missing(name) }
    let pipeline = try device.makeComputePipelineState(function: function)
    let stride = MemoryLayout<Int32>.stride
    guard var source = device.makeBuffer(bytes: input, length: input.count * stride, options: .storageModeShared) else {
        throw Failure.unavailable
    }
    let reduce = name.hasPrefix("reduce_")
    var count = UInt32(input.count)
    var gpuSeconds = 0.0
    var bufferBytes = 0
    repeat {
        let n = reduce ? (Int(count) + 1) / 2 : Int(count)
        guard let output = device.makeBuffer(length: n * stride, options: .storageModeShared),
              let command = queue.makeCommandBuffer(),
              let encoder = command.makeComputeCommandEncoder() else { throw Failure.dispatch }
        bufferBytes = max(bufferBytes, source.length + output.length)
        encoder.setComputePipelineState(pipeline)
        encoder.setBuffer(source, offset: 0, index: 0)
        encoder.setBuffer(output, offset: 0, index: 1)
        encoder.setBytes(&count, length: MemoryLayout<UInt32>.size, index: 2)
        encoder.dispatchThreadgroups(MTLSize(width: (n + 63) / 64, height: 1, depth: 1),
                                     threadsPerThreadgroup: MTLSize(width: 64, height: 1, depth: 1))
        encoder.endEncoding()
        command.commit()
        command.waitUntilCompleted()
        guard command.status == .completed else { throw Failure.dispatch }
        gpuSeconds += command.gpuEndTime - command.gpuStartTime
        source = output
        count = UInt32(n)
    } while reduce && count > 1
    let values = source.contents().bindMemory(to: Int32.self, capacity: Int(count))
    guard Array(UnsafeBufferPointer(start: values, count: Int(count))) == expected else {
        throw Failure.wrongResult(name, input.count)
    }
    print("\(name) passed with \(input.count) inputs, result \(expected), buffers \(bufferBytes) bytes, GPU \(gpuSeconds) s")
}

func load(_ path: String) throws -> MTLLibrary {
    let source = try String(contentsOfFile: path, encoding: .utf8)
    return try device.makeLibrary(source: source, options: nil)
}

let batch = try load(CommandLine.arguments[1])
try run(batch, "map_double", [-2, 4, 25], [-4, 8, 50])
try run(batch, "reduce_product", [2, 3, 4], [24])
for n: Int32 in [1, 63, 64, 65, 4097] {
    try run(batch, "reduce_total", Array(1...n), [n * (n + 1) / 2])
}
let fees = try load(CommandLine.arguments[2])
try run(fees, "map_add_two", [0, 40, 100], [2, 42, 102])
try run(fees, "map_sixteen_times", [-1, 0, 3], [-16, 0, 48])
