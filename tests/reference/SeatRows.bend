import Base

def seats(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n++p:
      Nat.add(seats(p), 1n+p)

law add_row:
  for +n: Nat
  {seats(1n+n) == Nat.add(seats(n), 1n+n) : Nat}

def add_row(n):
  {==}

def main() -> Nat:
  seats(10n)
