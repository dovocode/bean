import Base

type Ticket is Type:
  Fresh{amount: U32}

def redeem(ticket: Ticket) -> U32:
  match ticket:
    case Fresh{amount}:
      amount

def checkout(finish: U32 -> U32, fee: U32) -> U32:
  finish(fee)

def prepare(ticket: Ticket) -> U32 -> U32:
  fee => (redeem(ticket) + fee : U32)

def total(ticket: Ticket) -> U32:
  finish = prepare(ticket)
  checkout(finish, 2)

def main() -> U32:
  total(Fresh{7})
