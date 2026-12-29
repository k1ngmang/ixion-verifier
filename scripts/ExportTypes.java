import com.kingmang.ixion.api.IxApi;
import com.kingmang.ixion.ast.CaseExpression;
import com.kingmang.ixion.ast.DefStatement;
import com.kingmang.ixion.ast.ExpressionStatement;
import java.nio.file.Files;
import com.kingmang.ixion.runtime.*;
import com.kingmang.ixion.typechecker.SemanticTypes;
import com.kingmang.ixion.typechecker.Coercions;
import com.kingmang.ixion.types.DeclarationId;
import com.kingmang.ixion.types.DeclarationKind;
import com.kingmang.ixion.types.TypeParameter;
import com.kingmang.ixion.types.PrimitiveType;
import com.kingmang.ixion.types.Type;
import com.kingmang.ixion.types.TypeRelations;
import com.kingmang.ixion.types.UnionType;
import java.util.*;
import java.util.stream.Collectors;

/** Export concrete results, leaving the expected answers to the Lean model. */
class ExportTypes {
    record Sample(String input, Type semantic, IxType runtime) {}

    static final List<PrimitiveType> atoms = List.of(
        PrimitiveType.INT, PrimitiveType.FLOAT, PrimitiveType.DOUBLE, PrimitiveType.BOOL);
    static final List<BuiltInType> runtimeAtoms = List.of(
        BuiltInType.INT, BuiltInType.FLOAT, BuiltInType.DOUBLE, BuiltInType.BOOLEAN);
    static final Sample never = new Sample(".never", PrimitiveType.NEVER, NeverType.INSTANCE);
    static final Sample any = new Sample(".any", PrimitiveType.ANY, BuiltInType.ANY);
    static int checked = 0;

    static int id(Type t, List<PrimitiveType> ids) {
        int index = ids.indexOf(t);
        if (index < 0) throw new AssertionError("Unexpected alternative: " + t);
        return index;
    }

    static String form(Type t) {
        return form(t, atoms);
    }

    // Inspect the original shape before the JVM adapter can normalize it again.
    static String form(Type t, List<PrimitiveType> ids) {
        if (t == PrimitiveType.NEVER) return "(.finite [])";
        if (t == PrimitiveType.ANY) return ".top";
        if (t instanceof UnionType u) {
            if (u.getAlternatives().size() < 2) throw new AssertionError(u);
            return "(.finite " + u.getAlternatives().stream().map(a -> id(a, ids)).sorted().toList() + ")";
        }
        return "(.finite [" + id(t, ids) + "])";
    }

    static Sample union(List<Sample> inputs) {
        String raw = inputs.stream().map(Sample::input).collect(Collectors.joining(", ", "(ofList [", "])"));
        Type sem = UnionType.Companion.of(inputs.stream().map(Sample::semantic).toList());
        IxType jvm = com.kingmang.ixion.runtime.UnionType.Companion.of(
            inputs.stream().map(Sample::runtime).toList());
        if (jvm instanceof com.kingmang.ixion.runtime.UnionType u) {
            if (u.getTypes().size() < 2) throw new AssertionError(raw);
            for (IxType t : u.getTypes())
                if (!runtimeAtoms.contains(t)) throw new AssertionError(raw + " contains " + t);
        }
        if (!sem.equals(SemanticTypes.INSTANCE.of(jvm))) throw new AssertionError(raw + " differs on JVM");
        System.out.printf("example : normalize %s = %s := by decide%n", raw, form(sem));
        checked++;
        return new Sample(raw, sem, jvm);
    }

    static void substitutions(List<Sample> forms) {
        var owner = new DeclarationId("sample", "f", DeclarationKind.FUNCTION);
        var t = new TypeParameter(owner, 0, "T");
        var relations = TypeRelations.INSTANCE;
        for (Sample base : forms) {
            Type destination = UnionType.Companion.of(List.of(t, base.semantic()));
            System.out.printf("example : assignable widen (normalize (.union (.atom 4) %s)) (.finite [0]) = %s := by decide%n",
                base.input(), relations.isAssignable(destination, PrimitiveType.INT));
            for (Sample replacement : forms) {
                Type result = relations.substitute(destination, Map.of(t, replacement.semantic()));
                System.out.printf("example : normalize (substitute (fun i => if i = 4 then %s else .atom i) " +
                    "(.union (.atom 4) %s)) = %s := by decide%n", replacement.input(), base.input(), form(result));
                System.out.printf("example : assignable widen %s (.finite [0]) = %s := by decide%n",
                    form(result), relations.isAssignable(result, PrimitiveType.INT));
            }
        }
        System.err.printf("%d union substitutions with int assignment checks%n", forms.size() * forms.size());
    }

    /** Exercise TypeCheckVisitor.common through real case expressions without an expected type. */
    static List<Type> analyzeCases(List<List<Type>> triples, List<Type> samples) throws Exception {
        var expressions = List.of("'a'", "1", "1.0", "1.0d", "true", "std::panic(\"stop\")",
            "dynamic", "numbers", "mixed");
        var program = new StringBuilder("use <std>\n");
        for (int i = 0; i < triples.size(); i++) {
            var arms = triples.get(i).stream().map(t -> expressions.get(samples.indexOf(t))).toList();
            program.append("""
                def infer%d(n: int, dynamic: any, numbers: int | float, mixed: int | bool) {
                    case n { 0 => %s, 1 => %s, _ => %s }
                }
                """.formatted(i, arms.get(0), arms.get(1), arms.get(2)));
        }
        program.append("def main() {}\n");
        var root = Files.createTempDirectory("ixion-case-");
        var source = root.resolve("program.ix");
        try {
            Files.writeString(source, program);
            var api = new IxApi();
            var file = api.parse(root.toString(), "", "program.ix");
            api.analyze(false);
            var results = new ArrayList<Type>();
            for (var stmt : file.getStatements()) {
                if (!(stmt instanceof DefStatement fn) || !fn.identifier().startsWith("infer")) continue;
                var expr = (ExpressionStatement) fn.getBody().getStatements().getFirst();
                var match = (CaseExpression) expr.getExpression();
                var arms = match.getBranches().stream()
                    .map(branch -> SemanticTypes.INSTANCE.of(branch.getBody().getRealType())).toList();
                if (!arms.equals(triples.get(results.size())))
                    throw new AssertionError(fn.identifier() + " unexpected branch types " + arms);
                results.add(SemanticTypes.INSTANCE.of(match.getRealType()));
            }
            if (results.size() != triples.size()) throw new AssertionError("Missing case expressions");
            return results;
        } finally {
            Files.deleteIfExists(source);
            Files.deleteIfExists(root);
        }
    }

    static void commonTypes() throws Exception {
        // The common-type model uses numeric rank IDs, starting with char.
        var ids = List.of(PrimitiveType.CHAR, PrimitiveType.INT, PrimitiveType.FLOAT,
            PrimitiveType.DOUBLE, PrimitiveType.BOOL);
        var samples = new ArrayList<Type>(ids);
        samples.add(PrimitiveType.NEVER);
        samples.add(PrimitiveType.ANY);
        samples.add(UnionType.Companion.of(List.of(PrimitiveType.INT, PrimitiveType.FLOAT)));
        samples.add(UnionType.Companion.of(List.of(PrimitiveType.BOOL, PrimitiveType.INT)));
        var relations = TypeRelations.INSTANCE;
        System.out.println("example : Common.common [] = " + form(relations.commonType(List.of()), ids)
            + " := by decide");
        var triples = new ArrayList<List<Type>>();
        for (Type a : samples) for (Type b : samples) for (Type c : samples) triples.add(List.of(a, b, c));
        var inferred = analyzeCases(triples, samples);
        for (int i = 0; i < triples.size(); i++) {
            var inputs = triples.get(i);
            Type result = relations.commonType(inputs);
            if (!result.equals(inferred.get(i)))
                throw new AssertionError("case " + i + " " + inputs + " inferred " + inferred.get(i) +
                    ", TypeRelations returned " + result);
            for (Type input : inputs)
                if (!relations.isAssignable(result, input)) throw new AssertionError(inputs);
            System.out.printf("example : Common.common %s = %s := by decide%n",
                inputs.stream().map(t -> form(t, ids)).toList(), form(result, ids));
        }
        System.err.printf("%d common types, %d checked case expressions%n", 1 + triples.size(), inferred.size());
    }

    // Numeric IDs follow rank. Include a non-numeric alternative to test identity.
    static void remapping() {
        var kinds = List.of(BuiltInType.CHAR, BuiltInType.INT, BuiltInType.FLOAT,
            BuiltInType.DOUBLE, BuiltInType.BOOLEAN);
        List<Object> values = List.of('λ', 16_777_217, 3.5f, -9.0d, false);
        var sets = new ArrayList<List<Integer>>();
        for (int mask = 0; mask < 1 << kinds.size(); mask++) {
            var ids = new ArrayList<Integer>();
            for (int i = 0; i < kinds.size(); i++)
                if ((mask & (1 << i)) != 0) ids.add(i);
            if (ids.size() >= 2) sets.add(ids);
        }
        int conversions = 0;
        for (var dst : sets) for (var src : sets) {
            var expected = new com.kingmang.ixion.runtime.UnionType(dst.stream().map(kinds::get).toList());
            var actual = new com.kingmang.ixion.runtime.UnionType(src.stream().map(kinds::get).toList());
            boolean accepted = TypeRelations.INSTANCE.isAssignable(
                SemanticTypes.INSTANCE.of(expected), SemanticTypes.INSTANCE.of(actual));
            System.out.printf("example : assignable Common.widen (.finite %s) (.finite %s) = %s := by decide%n",
                dst, src, accepted);
            if (!accepted) continue;
            String table = Coercions.INSTANCE.unionMapping(expected, actual);
            for (int x : src) {
                Object input = values.get(x);
                Object output = UnionCoercions.convert(input, table);
                int y = kinds.indexOf(Coercions.INSTANCE.unionTarget(expected, kinds.get(x)));
                if (y < 0 || output.getClass() != values.get(y).getClass())
                    throw new AssertionError("Wrong tag for " + x + " with " + table);
                if (x == y && output != input) throw new AssertionError("Lost identity for " + x);
                System.out.printf("example : Remapping.convert (Remapping.mapping %s %s) %d = %d := by decide%n",
                    dst, src, x, y);
                conversions++;
            }
        }
        System.err.printf("%d union pairs, %d runtime tag checks%n", sets.size() * sets.size(), conversions);
    }

    public static void main(String[] args) throws Exception {
        System.out.println("""
            import Ixion
            open Ixion.Types.Union
            -- IDs 0..2 are int, float, double in widening order. ID 3 is bool.
            open Ixion.Types
            def number : Nat → Option Numeric
              | 0 => some .int
              | 1 => some .float
              | 2 => some .double
              | _ => none
            def widen (dst src : Nat) : Bool :=
              match number dst, number src with
              | some d, some s => canWiden d s
              | _, _ => false
            """);
        var forms = new ArrayList<Sample>();
        for (int mask = 0; mask < (1 << atoms.size()); mask++) {
            var members = new ArrayList<Sample>();
            for (int i = 0; i < atoms.size(); i++)
                if ((mask & (1 << i)) != 0)
                    members.add(new Sample("(.atom " + i + ")", atoms.get(i), runtimeAtoms.get(i)));
            forms.add(union(members));
        }
        forms.add(any);
        substitutions(forms);
        commonTypes();
        remapping();
        for (Sample dst : forms) {
            for (Sample src : forms) {
                union(List.of(dst, src, never, dst));
                System.out.printf("example : assignable widen %s %s = %s := by decide%n",
                    form(dst.semantic()), form(src.semantic()),
                    TypeRelations.INSTANCE.isAssignable(dst.semantic(), src.semantic()));
            }
        }
        // A reflected java.lang.Object must collapse the runtime union to built-in any.
        var external = new ExternalType(Object.class);
        if (com.kingmang.ixion.runtime.UnionType.Companion.of(List.of(BuiltInType.INT, external))
                != BuiltInType.ANY) throw new AssertionError("Object should absorb int");
        System.err.printf("%d union cases, %d assignments, JVM Object check%n", checked, forms.size() * forms.size());
    }
}
