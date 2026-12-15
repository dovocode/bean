import Base

type Statements is Data:
  EndOfYear{}
  Statement{amount: U32, rest: Statements}

def pair_total(bills: Statements, price: U32 -> U32) -> U32:
  match bills:
    case EndOfYear{}:
      0
    case Statement{+amount,rest}:
      match amount:
        case 0:
          pair_total(rest, price)
        case _:
          (price(amount) + pair_total(rest, next => (amount + next : U32)) : U32)

def main() -> U32:
  pair_total(Statement{5, Statement{7, Statement{2, EndOfYear{}}}}, first => 0)
