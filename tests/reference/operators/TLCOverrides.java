package tlc2.overrides;

import tlc2.value.impl.IntValue;

public final class TLCOverrides implements ITLCOverrides {
    public Class<?>[] get() { return new Class<?>[] {TLCOverrides.class}; }

    @TLAPlusOperator(identifier="Charge", module="CheckoutTool", warn=true)
    public static IntValue charge(IntValue x) {
        return IntValue.gen(Math.multiplyExact(x.val, 2));
    }
}
