import Base

type Batch is Data:
  One{amount: U32}
  Both{left: Batch, right: Batch}

def total(~payment: U32 -> U32, batch: Batch) -> U32:
  match batch:
    case One{amount}:
      payment(amount)
    case Both{left,right}:
      a b = total(~payment, left) total(~payment, right)
      (a + b : U32)

def main() -> U32:
  total(~(x => (x + 1 : U32)), Both{One{0}, One{7}})
