import com.kingmang.ixion.matching.*;
import com.kingmang.ixion.runtime.BuiltInType;
import com.kingmang.ixion.runtime.IxType;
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
        System.err.println("512 Boolean matrices × 9 usefulness queries");
    }
}
