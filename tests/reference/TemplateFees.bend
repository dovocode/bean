import Base

def twice(~change: U32 -> U32, amount: U32) -> U32:
  change(change(amount))

def add_two(+amount: U32) -> U32:
  twice(~(value => (value + 1 : U32)), amount)

def main() -> U32:
  add_two(40)
