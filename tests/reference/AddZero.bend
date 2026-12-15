import Base

law add_zero:
  for x: Nat
  {Nat.add(x, 0n) == x : Nat}

def add_zero(x):
  match x:
    case 0n:
      {==}
    case 1n+p:
      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

law same_total:
  for +x: Nat
  exs y: Nat
  {Nat.add(x, 0n) == y : Nat}

def same_total(x):
  (x, add_zero(x))

law split:
  for +x: Nat
  exs a: Nat
  exs b: Nat
  {Nat.add(a, b) == x : Nat}

def split(x):
  (x, (0n, add_zero(x)))
