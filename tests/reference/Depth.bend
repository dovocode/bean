import Base

def result(old: U32, r: Array<U32> & U32) -> U32:
  (cells, price) = r
  U32.add(U32.mul(old, 100), price)

def read(r: Array<U32> & U32) -> U32:
  (cells, old) = r
  result(old, Array.get(U32, cells, 8))

def main() -> U32:
  cells = Array.new(U32, 2n, 5)
  read(Array.swap(U32, cells, 4, 17))

law same_cell:
  {main() == 517 : U32}

def same_cell():
  {==}
