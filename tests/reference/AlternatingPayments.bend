import Base

type Bills is Data:
  NoBills{}
  Bill{amount: U32, rest: Bills}

type Turn is Data:
  SkipBill{}
  PayBill{}

def alternate(~charge: U32 -> U32, bills: Bills, turn: Turn) -> U32:
  match bills:
    case NoBills{}:
      0
    case Bill{amount,rest}:
      match turn:
        case SkipBill{}:
          alternate(~charge, rest, PayBill{})
        case PayBill{}:
          (charge(amount) + alternate(~charge, rest, SkipBill{}) : U32)

def main() -> U32:
  alternate(~(x => x), Bill{3, Bill{7, Bill{9, Bill{2, NoBills{}}}}}, SkipBill{})
