"""Call a trusted module without adding its directory to the import path."""
import asyncio
import importlib.util
import inspect
from pathlib import Path
import sys


async def main():
    goal = sys.stdin.buffer.read().decode("utf-8")
    path = Path(sys.argv[1])
    # CPython extensions export PyInit_<name>, before the ABI suffix.
    name = path.name.split(".", 1)[0]
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ValueError("expected a Python module or a compatible CPython extension")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    reply = module.prove(goal)
    if inspect.isawaitable(reply):
        reply = await reply
    if isinstance(reply, list):
        for step in reply:
            if not isinstance(step, str) or "\n" in step or "\r" in step:
                raise ValueError("expected one proof step per list item")
        reply = "\n".join(reply)
    if not isinstance(reply, str):
        raise ValueError("expected proof text or a list of steps")
    sys.stdout.buffer.write(reply.encode("utf-8"))


asyncio.run(main())
