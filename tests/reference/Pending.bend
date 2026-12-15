import Base

type Ticket is Type:
  Fresh{amount: U32}

type Payment is Type:
  Pending{finish: U32 -> U32}
  Cancelled{}

def redeem(ticket: Ticket) -> U32:
  match ticket:
    case Fresh{amount}:
      amount

def schedule(ticket: Ticket) -> Payment:
  Pending{fee => (redeem(ticket) + fee : U32)}

def collect(payment: Payment) -> U32:
  match payment:
    case Pending{finish}:
      finish(2)
    case Cancelled{}:
      0

def main() -> U32:
  collect(schedule(Fresh{7}))
