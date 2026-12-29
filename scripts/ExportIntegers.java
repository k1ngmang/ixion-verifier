import com.kingmang.ixion.ast.*;
import com.kingmang.ixion.lexer.*;
import com.kingmang.ixion.optimizer.ConstantFoldingVisitor;
import com.kingmang.ixion.runtime.BuiltInType;
import static com.kingmang.ixion.lexer.TokenType.*;

/** Compare both Java arithmetic and Ixion rewrites with the Lean reference. */
class ExportIntegers {
    static LiteralExpression literal(int value) {
        var e = new LiteralExpression(null, new Token(INT, 1, 1, Integer.toString(value)));
        e.setRealType(BuiltInType.INT);
        return e;
    }

    static String word(int n) {
        return "(BitVec.ofInt 32 (" + n + "))";
    }

    static String operation(TokenType op) {
        return switch (op) {
            case ADD -> ".add";
            case SUB -> ".sub";
            case MUL -> ".mul";
            case DIV -> ".div";
            case MOD -> ".rem";
            default -> throw new AssertionError(op);
        };
    }

    static String javaResult(int a, TokenType op, int b) {
        try {
            int result = switch (op) {
                case ADD -> a + b;
                case SUB -> a - b;
                case MUL -> a * b;
                case DIV -> a / b;
                case MOD -> a % b;
                default -> throw new AssertionError(op);
            };
            return "some " + word(result);
        } catch (ArithmeticException e) {
            return "none";
        }
    }

    static String encode(Expression e) {
        if (e.getRealType() != BuiltInType.INT) throw new AssertionError(e);
        if (e instanceof LiteralExpression l && l.getLiteral().getType() == INT)
            return "(.lit " + word(Integer.parseInt(l.getLiteral().getSource())) + ")";
        if (e instanceof BinaryExpression b)
            return "(.bin " + operation(b.getOperator().getType()) + " " +
                encode(b.getLeft()) + " " + encode(b.getRight()) + ")";
        throw new AssertionError(e);
    }

    public static void main(String[] args) {
        int[] values = {Integer.MIN_VALUE, -7, -1, 0, 1, 3, 50000, Integer.MAX_VALUE};
        var visitor = new ConstantFoldingVisitor();
        System.out.println("import Ixion\nopen Ixion.Integer");
        for (TokenType op : new TokenType[]{ADD, SUB, MUL, DIV, MOD})
            for (int a : values) for (int b : values) {
                var input = new BinaryExpression(null, literal(a), new Token(op, 1, 1, op.name()), literal(b));
                input.setRealType(BuiltInType.INT);
                String before = encode(input);
                String result = javaResult(a, op, b);
                System.out.printf("example : eval (fun _ => 0) %s = %s := by decide%n", before, result);
                String after = encode(visitor.rewriteExpression(input));
                System.out.printf("#eval if eval (fun _ => 0) %s == eval (fun _ => 0) %s then pure () " +
                    "else IO.println \"Mismatch: %d %s %d, JVM %s, Ixion %s\"%n",
                    before, after, a, op, b, result, after);
            }
    }
}
