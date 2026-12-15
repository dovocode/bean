import Base

def subscription(~bill: U32 -> U32, +rate: U32, months: Nat) -> U32:
  match months:
    case 0n:
      0
    case 1n+rest:
      (bill(rate) + subscription(~(price => (price + 1 : U32)), rate, rest) : U32)

def main() -> U32:
  subscription(~(price => 0), 7, 3n)
