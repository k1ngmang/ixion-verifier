import com.kingmang.ixion.types.*;
import java.util.*;
import static com.kingmang.ixion.types.PrimitiveType.*;

/** Serialize a closed set of fixtures, including owner identity but not display names. */
class ExportStructural {
    static final DeclarationId box = new DeclarationId("demo", "Box", DeclarationKind.STRUCT);
    static final DeclarationId other = new DeclarationId("other", "Box", DeclarationKind.STRUCT);
    static final TypeParameter t = new TypeParameter(box, 0, "T");
    static final TypeParameter u = new TypeParameter(other, 0, "T");

    static String decl(DeclarationId d) {
        if (d.equals(box)) return "⟨\"demo\", \"Box\", .struct⟩";
        if (d.equals(other)) return "⟨\"other\", \"Box\", .struct⟩";
        throw new AssertionError(d);
    }

    static String args(List<Type> types) {
        String out = ".nil";
        for (Type t : types.reversed()) out = "(.cons " + lean(t) + " " + out + ")";
        return out;
    }

    static String lean(Type type) {
        return switch (type) {
            case PrimitiveType.INT -> "(.num .int)";
            case PrimitiveType.FLOAT -> "(.num .float)";
            case PrimitiveType.ANY -> ".any";
            case PrimitiveType.NEVER -> ".never";
            case UnresolvedType x -> ".unknown";
            case TypeParameter p -> "(.param ⟨" + decl(p.getOwner()) + ", " + p.getIndex() + "⟩)";
            case ListType l -> "(.list " + lean(l.getElement()) + ")";
            case TupleType t -> "(.tuple " + lean(t.getElements().getFirst()) + " " +
                args(t.getElements().subList(1, t.getElements().size())) + ")";
            case FunctionType f -> "(.fn " + args(f.getParameters()) + " " + lean(f.getResult()) + ")";
            case AppliedType a -> "(.applied " + decl(a.getDeclaration()) + " " + args(a.getArguments()) + ")";
            default -> throw new AssertionError(type);
        };
    }

    public static void main(String[] argv) {
        System.out.println("import Ixion\nopen Ixion.Types.Structural");
        var types = new ArrayList<Type>(List.of(t, u, new TypeParameter(box, 0, "Renamed"),
            new TypeParameter(box, 1, "T"), new AppliedType(other, List.of(INT)),
            new TupleType(List.of(FLOAT, INT)), new FunctionType(List.of(), INT)));
        for (Type a : List.of(INT, FLOAT, ANY, NEVER, new UnresolvedType("X"), t)) {
            types.add(a);
            types.add(new ListType(a));
            types.add(new TupleType(List.of(INT, a)));
            types.add(new AppliedType(box, List.of(a)));
            types.add(new FunctionType(List.of(a), INT));
            types.add(new FunctionType(List.of(INT), a));
        }
        for (int i = 0; i < types.size(); i++)
            System.out.printf("def t%d : Ty := %s%n", i, lean(types.get(i)));
        for (int i = 0; i < types.size(); i++)
            for (int j = 0; j < types.size(); j++)
                System.out.printf("example : assignable t%d t%d = %s := by decide%n", i, j,
                    TypeRelations.INSTANCE.isAssignable(types.get(i), types.get(j)));
        System.err.printf("%d structural assignments%n", types.size() * types.size());
    }
}
