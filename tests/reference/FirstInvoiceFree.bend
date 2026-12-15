import Base

type Invoices is Data:
  FinishedInvoices{}
  Invoice{amount: U32, rest: Invoices}

def collect(amount: U32) -> U32:
  amount

def total_due(~current: U32 -> U32, invoices: Invoices) -> U32:
  match invoices:
    case FinishedInvoices{}:
      0
    case Invoice{amount,rest}:
      (current(amount) + total_due(~collect, rest) : U32)

def main() -> U32:
  total_due(~(x => 0), Invoice{5, Invoice{7, Invoice{2, FinishedInvoices{}}}})
