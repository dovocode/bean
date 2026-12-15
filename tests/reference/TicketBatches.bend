import Base

type Ticket is Type:
  Fresh{id: U32}

type Batch is Type:
  One{item: Ticket}
  Both{left: Batch, right: Batch}

def redeem(t: Ticket) -> U32:
  match t:
    case Fresh{id}:
      id

def combine(a: Ticket, b: Ticket) -> Ticket:
  Fresh{(redeem(a) + redeem(b) : U32)}

def collect(items: Batch) -> Ticket:
  match items:
    case One{item}:
      item
    case Both{left,right}:
      a b = collect(left) collect(right)
      combine(a, b)

def main() -> U32:
  redeem(collect(Both{One{Fresh{7}}, One{Fresh{2}}}))
