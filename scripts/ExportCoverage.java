import com.kingmang.ixion.matching.*;
import com.kingmang.ixion.runtime.BuiltInType;
import com.kingmang.ixion.runtime.IxType;
import com.kingmang.ixion.runtime.CollectionUtil;
import com.kingmang.ixion.runtime.MatchRuntime;
import com.kingmang.ixion.runtime.ListType;
import com.kingmang.ixion.runtime.AdtDeclaration;
import com.kingmang.ixion.runtime.AdtVariant;
import com.kingmang.ixion.runtime.NeverType;
import com.kingmang.ixion.types.DeclarationId;
import com.kingmang.ixion.types.DeclarationKind;
import java.util.*;
import java.util.stream.Collectors;

class ExportCoverage {
    static CoverPattern pattern(Boolean value) {
        var ctor = value == null ? null :
            new CoverConstructor("literal:bool:" + value, value.toString(), List.of());
        return new CoverPattern(ctor, List.of());
    }

    static String lean(List<CoverPattern> row) {
        return row.stream().map(p -> p.getConstructor() == null ? "none" :
            "some " + p.getConstructor().getLabel()).collect(Collectors.joining(", ", "[", "]"));
    }

    static void lists(List<List<CoverPattern>> prefixes) {
        var list = new ListType(BuiltInType.BOOLEAN);
        var wildcard = pattern(null);
        var nil = PatternChecker.Companion.nilConstructor();
        var cons = PatternChecker.Companion.consConstructor(list);
        var plans = new ArrayList<CoverPattern>();
        var terms = new ArrayList<String>();
        System.out.println("open Ixion.Matching.Lists");
        for (var fields : prefixes) for (boolean rest : new boolean[]{false, true}) {
            var cover = rest ? wildcard : new CoverPattern(nil, List.of());
            for (var head : fields.reversed()) cover = new CoverPattern(cons, List.of(head, cover));
            plans.add(cover);
            String pat = "⟨" + lean(fields) + ", " + rest + "⟩";
            terms.add(pat);
            var tests = fields.stream().<PatternTest>map(p -> p.getConstructor() == null ?
                PatternTest.AnyValue.INSTANCE : new PatternTest.Literal("bool", p.getConstructor().getLabel())).toList();
            var sequence = new PatternTest.Sequence(tests, rest ? PatternTest.AnyValue.INSTANCE : null);
            var encoded = PatternCodec.INSTANCE.encode(sequence);
            for (int n = 0; n <= 4; n++) for (int bits = 0; bits < (1 << n); bits++) {
                var values = new ArrayList<Boolean>();
                for (int i = 0; i < n; i++) values.add((bits & (1 << i)) != 0);
                var input = new CollectionUtil.IxListWrapper(values, "BOOLEAN");
                boolean actual = MatchRuntime.matches(input, encoded, new String[0]);
                System.out.printf("example : matchesList %s %s = %s := by decide%n", pat, values, actual);
                if (!actual) continue;
                for (int i = 0; i < fields.size(); i++)
                    if (!values.get(i).equals(MatchRuntime.extract(input, "i" + i)))
                        throw new AssertionError("element " + i);
                if (rest) {
                    var suffix = (CollectionUtil.IxListWrapper) MatchRuntime.extract(input, "r" + fields.size());
                    if (suffix.size() != n - fields.size()) throw new AssertionError("tail length");
                    for (int i = 0; i < suffix.size(); i++)
                        if (!values.get(i + fields.size()).equals(suffix.element(i)))
                            throw new AssertionError("tail " + i);
                }
            }
        }
        var rng = new Random(7391);
        for (int trial = 0; trial < 256; trial++) {
            var rows = new ArrayList<List<CoverPattern>>();
            var patterns = new ArrayList<String>();
            // Alternate between matrices with and without the empty-list case.
            if (trial % 2 == 0) {
                rows.add(List.of(plans.getFirst()));
                patterns.add(terms.getFirst());
            }
            int count = rng.nextInt(10);
            for (int i = 0; i < count; i++) {
                int index = rng.nextInt(plans.size());
                rows.add(List.of(plans.get(index)));
                patterns.add(terms.get(index));
            }
            boolean complete = new PatternCoverage().witness(rows, List.of(wildcard), List.of(list), 0) == null;
            System.out.printf("#eval unless exhaustive %s == %s do throw (IO.userError \"list matrix %d\")%n",
                patterns, complete, trial);
        }
        System.err.printf("%d list matches, 256 coverage queries%n", 31 * plans.size());
    }

    static void variants(boolean emptyPayload) {
        var id = new DeclarationId("demo", "Choice", DeclarationKind.ADT);
        var decl = new AdtDeclaration(id, List.of());
        var first = new AdtVariant("Empty", List.of());
        IxType payload = emptyPayload ? NeverType.INSTANCE : BuiltInType.BOOLEAN;
        var second = new AdtVariant("Item", List.of(new kotlin.Pair<>("value", payload)));
        decl.getVariants().addAll(List.of(first, second));
        var type = decl.applied(List.of());
        var empty = PatternChecker.Companion.adtConstructor(type, first);
        var item = PatternChecker.Companion.adtConstructor(type, second);
        var candidates = new ArrayList<CoverPattern>();
        var patterns = new ArrayList<String>();
        candidates.add(pattern(null));
        patterns.add(".wild");
        candidates.add(new CoverPattern(empty, List.of()));
        patterns.add("(.arm 0 [])");
        if (!emptyPayload) {
            for (var field : List.of(pattern(null), pattern(true), pattern(false))) {
                candidates.add(new CoverPattern(item, List.of(field)));
                patterns.add("(.arm 1 " + lean(List.of(field)) + ")");
            }
        }
        for (int mask = 0; mask < 1 << candidates.size(); mask++) {
            var rows = new ArrayList<List<CoverPattern>>();
            var terms = new ArrayList<String>();
            for (int i = 0; i < candidates.size(); i++)
                if ((mask & (1 << i)) != 0) {
                    rows.add(List.of(candidates.get(i)));
                    terms.add(patterns.get(i));
                }
            boolean complete = new PatternCoverage().witness(rows, List.of(pattern(null)), List.of(type), 0) == null;
            System.out.printf("example : Variants.exhaustive [⟨0, 0, false⟩, ⟨1, 1, %s⟩] %s = %s := by decide%n",
                emptyPayload, terms, complete);
        }
    }

    static AdtDeclaration declaration(String name) {
        return new AdtDeclaration(new DeclarationId("recursive", name, DeclarationKind.ADT), List.of());
    }

    // Four possible constructors per type: base, left, right, or both fields.
    static List<List<Integer>> populate(AdtDeclaration d, int mask, List<IxType> refs) {
        var constructors = new ArrayList<List<Integer>>();
        for (int bits = 0; bits < 4; bits++) {
            if ((mask & (1 << bits)) == 0) continue;
            var ids = new ArrayList<Integer>();
            var fields = new ArrayList<kotlin.Pair<String, IxType>>();
            for (int j = 0; j < 2; j++) if ((bits & (1 << j)) != 0) {
                ids.add(j);
                fields.add(new kotlin.Pair<>("f" + j, refs.get(j)));
            }
            constructors.add(ids);
            d.getVariants().add(new AdtVariant("C" + bits, fields));
        }
        return constructors;
    }

    static void recursiveTypes() {
        System.out.println("""
            open Ixion.Matching.Inhabitation
            def checkGraph (a b : List (List Nat)) (root : Nat) (actual : Bool) : IO Unit := do
              let g : Graph := fun i => if i = 0 then a else b
              unless search g true 65 [] root == actual do
                throw (IO.userError s!"inhabitation mismatch {a} {b} root {root}")
            """);
        for (int mask = 0; mask < 256; mask++) {
            var left = declaration("Left");
            var right = declaration("Right");
            List<IxType> refs = List.of(left.applied(List.of()), right.applied(List.of()));
            var a = populate(left, mask & 15, refs);
            var b = populate(right, mask >> 4, refs);
            for (int i = 0; i < 2; i++) {
                var box = declaration("Box");
                box.getVariants().add(new AdtVariant("Wrap", List.of(new kotlin.Pair<>("x", refs.get(i)))));
                var ctors = PatternChecker.Companion.universe(box.applied(List.of()));
                if (ctors == null) throw new AssertionError("unknown Box universe");
                System.out.printf("#eval checkGraph %s %s %d %s%n", a, b, i, !ctors.isEmpty());
            }
        }
        System.err.println("512 recursive type inhabitation checks");
    }

    public static void main(String[] args) {
        var patterns = List.of(pattern(null), pattern(true), pattern(false));
        var queries = new ArrayList<List<CoverPattern>>();
        for (var x : patterns) for (var y : patterns) queries.add(List.of(x, y));
        List<IxType> types = List.of(BuiltInType.BOOLEAN, BuiltInType.BOOLEAN);
        System.out.println("import Ixion\nopen Ixion.Matching");
        System.out.println("def queries : Matrix := " +
            queries.stream().map(ExportCoverage::lean).toList());
        System.out.println("""
            def checkMatrix (id : Nat) (rows : Matrix) (answers : List Bool) : IO Unit := do
              unless queries.map (useful rows) == answers do
                throw (IO.userError s!"PatternCoverage disagrees on matrix {id}")
            """);
        for (int mask = 0; mask < 1 << queries.size(); mask++) {
            var rows = new ArrayList<List<CoverPattern>>();
            for (int i = 0; i < queries.size(); i++)
                if ((mask & (1 << i)) != 0) rows.add(queries.get(i));
            var answers = queries.stream().map(q ->
                new PatternCoverage().witness(rows, q, types, 0) != null).toList();
            System.out.printf("#eval checkMatrix %d %s %s%n", mask,
                rows.stream().map(ExportCoverage::lean).toList(), answers);
        }
        var prefixes = new ArrayList<List<CoverPattern>>();
        prefixes.add(List.of());
        for (var p : patterns) prefixes.add(List.of(p));
        prefixes.addAll(queries);
        lists(prefixes);
        variants(false);
        variants(true);
        recursiveTypes();
        System.err.println("36 enum coverage checks");
        System.err.println("512 Boolean matrices × 9 usefulness queries");
    }
}
