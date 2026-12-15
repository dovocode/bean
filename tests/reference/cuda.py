"""Compile the emitted CUDA source to PTX with NVIDIA NVRTC. No GPU is required."""
import ctypes as c
import os
from pathlib import Path
import subprocess

compiler = c.CDLL(os.environ.get("NVRTC_LIBRARY", "libnvrtc.so.12"))
bean = Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "debug" / "bean"


def check(code):
    if code != 0:
        raise RuntimeError(f"NVRTC error {code}")


def compile_ptx(source):
    program = c.c_void_p()
    check(compiler.nvrtcCreateProgram(c.byref(program), source, b"example.cu", 0, None, None))
    try:
        options = (c.c_char_p * 1)(b"--gpu-architecture=compute_80")
        status = compiler.nvrtcCompileProgram(program, len(options), options)
        size = c.c_size_t()
        if status:
            check(compiler.nvrtcGetProgramLogSize(program, c.byref(size)))
            log = c.create_string_buffer(size.value)
            check(compiler.nvrtcGetProgramLog(program, log))
            raise RuntimeError(log.value.decode())
        check(compiler.nvrtcGetPTXSize(program, c.byref(size)))
        output = c.create_string_buffer(size.value)
        check(compiler.nvrtcGetPTX(program, output))
        return output.value
    finally:
        check(compiler.nvrtcDestroyProgram(c.byref(program)))


for example, kernels in [
    ("batch", ["map_double", "reduce_total", "reduce_product"]),
    ("template_fees", ["map_add_two", "map_sixteen_times"]),
]:
    code = subprocess.check_output([bean, "emit", "cuda", f"examples/{example}.bean"])
    ptx = compile_ptx(code)
    for kernel in kernels:
        if f".entry {kernel}(".encode() not in ptx:
            raise RuntimeError(f"missing kernel {kernel}")
    print(f"{example} compiled to PTX, checked {len(kernels)} kernels")
