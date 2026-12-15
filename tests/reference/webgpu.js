// The first line holds signed integers. The rest is shader source, never JS.
const text = await new Response(Deno.stdin.readable).text();
const split = text.indexOf("\n");
const input = text.slice(0, split).trim();
if (split < 0 || !input) throw new Error("expected at least one signed integer");
const values = Int32Array.from(input.split(/\s+/), token => {
  const n = Number(token);
  if (!/^[+-]?\d+$/.test(token) || n < -2147483648 || n > 2147483647) {
    throw new Error("expected a signed 32-bit integer");
  }
  return n;
});
const entryPoint = Deno.args[0];
const reduce = entryPoint.startsWith("reduce_");
const adapter = await navigator.gpu.requestAdapter();
if (!adapter) throw new Error("No WebGPU adapter available");
const device = await adapter.requestDevice();
const info = adapter.info;
console.error(
  `WebGPU: ${info.description} (${
    info.isFallbackAdapter ? "fallback" : "native"
  })`,
);

try {
  device.pushErrorScope("validation");
  const module = device.createShaderModule({ code: text.slice(split + 1) });
  const errors = (await module.getCompilationInfo()).messages.filter((m) =>
    m.type === "error"
  );
  if (errors.length) {
    throw new Error(
      errors.map((m) => `WGSL line ${m.lineNum}: ${m.message}`).join("\n"),
    );
  }
  const pipeline = await device.createComputePipelineAsync({
    layout: "auto",
    compute: { module, entryPoint },
  });
  const storage = GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST |
    GPUBufferUsage.COPY_SRC;
  let input = device.createBuffer({ size: values.byteLength, usage: storage });
  device.queue.writeBuffer(input, 0, values);
  const encoder = device.createCommandEncoder();
  let length = values.length;
  do {
    const groups = Math.ceil(length / 64);
    if (groups > device.limits.maxComputeWorkgroupsPerDimension) {
      throw new Error("Input exceeds the WebGPU dispatch limit");
    }
    length = reduce ? groups : length;
    const output = device.createBuffer({ size: 4 * length, usage: storage });
    const pass = encoder.beginComputePass();
    pass.setPipeline(pipeline);
    pass.setBindGroup(
      0,
      device.createBindGroup({
        layout: pipeline.getBindGroupLayout(0),
        entries: [
          { binding: 0, resource: { buffer: input } },
          { binding: 1, resource: { buffer: output } },
        ],
      }),
    );
    pass.dispatchWorkgroups(groups);
    pass.end();
    input = output;
  } while (reduce && length > 1);

  const readback = device.createBuffer({
    size: length * 4,
    usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
  });
  encoder.copyBufferToBuffer(input, 0, readback, 0, length * 4);
  device.queue.submit([encoder.finish()]);
  const error = await device.popErrorScope();
  if (error) throw new Error(error.message);
  await readback.mapAsync(GPUMapMode.READ);
  console.log(new Int32Array(readback.getMappedRange()).join(" "));
  readback.unmap();
} finally {
  device.destroy();
}
