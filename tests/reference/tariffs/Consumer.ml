open Quotes
let () =
  let basket = Group (Single 5, Single 7) in
  assert (standard basket = 14);
  assert (express basket = 15);
  Printf.printf "%d\n" (standard basket)
