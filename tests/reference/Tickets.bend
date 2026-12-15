import Base

type Ticket is Type:
  Fresh{id: U32}

type Envelope is Type:
  Sealed{ticket: Ticket}

def redeem(envelope: Envelope) -> U32:
  match envelope:
    case Sealed{ticket}:
      match ticket:
        case Fresh{id}:
          id

def deliver(-T: Type, value: T) -> T:
  value

def use_once(envelope: Envelope) -> U32:
  redeem(deliver(Envelope, envelope))

def main() -> U32:
  use_once(Sealed{Fresh{7}})
