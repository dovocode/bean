----------------------------- MODULE Checkout -----------------------------
EXTENDS Integers, TLC
(* --algorithm Checkout
variables waiting = 1, paid = 0;
define
  Paid == paid = 1
end define;
process Customer = 1
begin
Pay:
  await waiting = 1;
  paid := 1;
Leave:
  waiting := 0;
end process;
process Cashier = 2
begin
CheckPayment:
  await Paid;
  assert waiting = 0 \/ waiting = 1;
  either goto Email; or goto PrintReceipt; end either;
Email:
  goto Done;
PrintReceipt:
  skip;
end process;
end algorithm; *)
===========================================================================
