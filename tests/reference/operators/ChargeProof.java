// Adapt a trusted unary TLC integer operator to Bean's witness protocol.
import java.nio.charset.StandardCharsets;
import java.util.regex.Pattern;
import tlc2.overrides.TLAPlusOperator;
import tlc2.overrides.TLCOverrides;
import tlc2.value.impl.IntValue;

class ChargeProof {
    public static void main(String[] args) throws Exception {
        var input = new String(System.in.readAllBytes(), StandardCharsets.UTF_8).trim();
        var goal = Pattern.compile("⊢ ∃ total : Nat, total = ([0-9]+) [*] 2").matcher(input);
        if (!goal.matches()) throw new IllegalArgumentException("Expected a price goal");
        var amount = IntValue.gen(Integer.parseInt(goal.group(1)));
        for (var type : new TLCOverrides().get()) {
            for (var method : type.getDeclaredMethods()) {
                var operator = method.getAnnotation(TLAPlusOperator.class);
                if (operator == null || !operator.module().equals("CheckoutTool")
                        || !operator.identifier().equals("Charge")) continue;
                if (method.getParameterCount() != 1 || method.getParameterTypes()[0] != IntValue.class)
                    throw new IllegalArgumentException("Expected a unary integer operator");
                var total = (IntValue) method.invoke(null, amount);
                System.out.println("choose " + total.val);
                System.out.println("arithmetic");
                return;
            }
        }
        throw new IllegalArgumentException("Missing CheckoutTool!Charge");
    }
}
