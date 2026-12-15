----------------------------- MODULE CheckoutBraces -----------------------------
EXTENDS Integers, TLC
(* --algorithm CheckoutBraces {
  variables waiting = 1, paid = 0;
  define { Paid == paid = 1 }
  process (Customer = 1) {
    Pay: await waiting = 1;
         paid := 1;
    Leave: waiting := 0;
  }
  process (Cashier = 2) {
    CheckPayment: await Paid;
                  assert waiting = 0 \/ waiting = 1;
                  either { goto Email; } or { goto PrintReceipt; };
    Email: goto Done;
    PrintReceipt: skip;
  }
} *)
===========================================================================
