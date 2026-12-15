macro "withFee " x:term : term => `(($x : UInt32) + 2)

@[export bean_quote]
def charge (amount : UInt32) : UInt32 := withFee amount
