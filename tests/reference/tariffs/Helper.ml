(* A fresh process receives one Bean goal. No Rocq runtime or saved answers. *)
let () =
  let goal = read_line () in
  Scanf.sscanf goal "⊢ ∃ amount : Nat, amount = %d + 2%!" (fun price ->
    Printf.printf "choose %d\narithmetic\n" (Quotes.standard (Single price)))
