import Base

type Quote is Data:
  Quoted{value: U32}

def quoted_amount(offer: Quote) -> U32:
  match offer:
    case Quoted{amount}:
      amount

def renew(months: Nat, offer: Quote, price: U32 -> U32) -> U32:
  match months:
    case 0n:
      0
    case 1n+rest:
      match offer:
        case Quoted{+amount}:
          match amount:
            case 0:
              0
            case _:
              (price(1) + renew(rest, Quoted{amount}, fee => (quoted_amount(Quoted{amount}) + fee : U32)) : U32)

def main() -> U32:
  renew(3n, Quoted{7}, fee => 0)
