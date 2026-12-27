import com.kingmang.ixion.ast.*;
import com.kingmang.ixion.lexer.*;
import com.kingmang.ixion.optimizer.BooleanAlgebraVisitor;
import com.kingmang.ixion.runtime.BuiltInType;
import java.util.Random;
import static com.kingmang.ixion.lexer.TokenType.*;

class Export {
    static final Random random = new Random(7391);
    static final TokenType[] ops = {AND, OR, XOR, EQUAL, NOTEQUAL};

    static Token token(TokenType kind, String text) {
        return new Token(kind, 1, 1, text);
    }

    static Expression bool(Expression e) {
        e.setRealType(BuiltInType.BOOLEAN);
        return e;
    }

    static Expression var(int i) {
        return bool(new IdentifierExpression(null, token(IDENTIFIER, "x" + i)));
    }

    static Expression bin(Expression a, TokenType op, Expression b) {
        return bool(new BinaryExpression(null, a, token(op, op.name()), b));
    }

    static Expression generate(int depth) {
        if (depth == 0) {
            if (random.nextInt(5) != 0) return var(random.nextInt(8));
            boolean b = random.nextBoolean();
            return bool(new LiteralExpression(null, token(b ? TRUE : FALSE, String.valueOf(b))));
        }
        if (random.nextInt(4) == 0)
            return bool(new PrefixExpression(null, token(NOT, "!"), generate(depth - 1)));
        return bin(generate(depth - 1), ops[random.nextInt(ops.length)], generate(depth - 1));
    }

    static String lean(Expression e) {
        if (e.getRealType() != BuiltInType.BOOLEAN) throw new AssertionError(e);
        if (e instanceof IdentifierExpression id) {
            String name = id.getIdentifier().getSource();
            if (!name.matches("x[0-9]+")) throw new AssertionError(name);
            return "(.var " + name.substring(1) + ")";
        }
        if (e instanceof LiteralExpression l) return switch (l.getLiteral().getType()) {
            case TRUE -> "(.lit true)";
            case FALSE -> "(.lit false)";
            default -> throw new AssertionError(l);
        };
        if (e instanceof PrefixExpression p && p.getOperator().getType() == NOT)
            return "(.neg " + lean(p.getRight()) + ")";
        if (e instanceof BinaryExpression b) {
            String op = switch (b.getOperator().getType()) {
                case AND -> "conj";
                case OR -> "disj";
                case EQUAL -> "eq";
                case NOTEQUAL -> "ne";
                case XOR -> "xor";
                default -> throw new AssertionError(b);
            };
            return "(.bin ." + op + " " + lean(b.getLeft()) + " " + lean(b.getRight()) + ")";
        }
        throw new AssertionError(e);
    }

    static int changed = 0;
    static void check(Expression input) {
        String before = lean(input);
        String after = lean(new BooleanAlgebraVisitor().rewriteExpression(input));
        if (!before.equals(after)) changed++;
        System.out.printf("example (ρ : Env) : eval ρ %s = eval ρ %s := by\n" +
            "  simp only [eval, Op.run] <;> bv_decide\n" +
            "example : nodes %s ≤ nodes %s := by decide\n", before, after, after, before);
    }

    public static void main(String[] args) {
        System.out.println("import Ixion\nopen Ixion.Boolean");
        check(bin(bin(var(0), XOR, var(1)), XOR, var(0)));
        Expression wide = var(0);
        for (int i = 1; i <= 8; i++) wide = bin(wide, XOR, var(i));
        check(wide);
        for (int i = 0; i < 48; i++) check(generate(4));
        if (changed == 0) throw new AssertionError("no rewrites");
        System.err.println("50 AST pairs, " + changed + " changed");
    }
}
