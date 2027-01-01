import com.kingmang.ixion.runtime.*;
import com.kingmang.ixion.typechecker.SemanticTypes;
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

    static void commonTypes() {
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
        for (Type a : samples) for (Type b : samples) for (Type c : samples) {
            var inputs = List.of(a, b, c);
            Type result = relations.commonType(inputs);
            for (Type input : inputs)
                if (!relations.isAssignable(result, input)) throw new AssertionError(inputs);
            System.out.printf("example : Common.common %s = %s := by decide%n",
                inputs.stream().map(t -> form(t, ids)).toList(), form(result, ids));
        }
        System.err.printf("%d common type checks%n", 1 + samples.size() * samples.size() * samples.size());
    }

    public static void main(String[] args) {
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
