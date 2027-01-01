import com.kingmang.ixion.api.Context;
import com.kingmang.ixion.ast.*;
import com.kingmang.ixion.runtime.BuiltInType;
import com.kingmang.ixion.runtime.NeverType;
import com.kingmang.ixion.typechecker.ControlFlow;
import java.util.*;

class ExportFlow {
    record Sample(Statement stmt, String lean) {}

    static BlockStatement block(Statement... xs) {
        return new BlockStatement(null, new ArrayList<>(Arrays.asList(xs)), new Context());
    }

    static Expression expr(boolean never) {
        var e = new EmptyExpression(null);
        e.setRealType(never ? NeverType.INSTANCE : BuiltInType.BOOLEAN);
        return e;
    }

    static int count = 0;

    static void check(Sample s) {
        System.out.printf("example : exits %s = %s := by decide%n", s.lean(),
            ControlFlow.INSTANCE.exits(s.stmt()));
        count++;
    }

    public static void main(String[] args) {
        System.out.println("import Ixion\nopen Ixion.Flow");
        var leaves = List.of(
            new Sample(null, ".skip"),
            new Sample(block(), "(block [])"),
            new Sample(new ReturnStatement(null, expr(false)), ".ret"),
            new Sample(new ExpressionStatement(null, expr(false)), "(.expr false)"),
            new Sample(new ExpressionStatement(null, expr(true)), "(.expr true)"));
        var cases = new ArrayList<>(leaves);
        for (var a : leaves) {
            cases.add(new Sample(new WhileStatement(null, expr(false), block(a.stmt())),
                "(.loop " + a.lean() + ")"));
            for (var b : leaves) {
                cases.add(new Sample(new IfStatement(null, expr(false), block(a.stmt()), b.stmt()),
                    "(.branch " + a.lean() + " " + b.lean() + ")"));
            }
        }
        for (var a : cases) {
            check(a);
            for (var b : leaves) for (var c : leaves)
                check(new Sample(block(b.stmt(), a.stmt(), c.stmt()),
                    "(block [" + b.lean() + ", " + a.lean() + ", " + c.lean() + "])"));
        }
        System.err.printf("%d control-flow decisions%n", count);
    }
}
