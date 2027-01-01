import com.kingmang.ixion.api.IxApi;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;

class ExportCharRemainder {
    // Include the sign boundary, surrogate boundaries, zero and ASCII digits.
    static final char[] UNITS = {0, 1, 2, '2', '9', 0x7fff, 0x8000, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0xffff};

    static void check(Method method, char x, char y, Object... args) throws Exception {
        String result;
        try {
            char value = (Character) method.invoke(null, args);
            result = "some " + (int) value;
        } catch (InvocationTargetException e) {
            if (!(e.getCause() instanceof ArithmeticException)) throw e;
            result = "none";
        }
        System.out.printf("example : remainder %d %d = %s := by decide%n", (int) x, (int) y, result);
    }

    public static void main(String[] args) throws Exception {
        System.out.println("import Ixion.Codegen.CharRemainder\nopen Ixion.CharRemainder");
        for (boolean optimize : new boolean[]{false, true}) {
            Path root = Files.createTempDirectory(Path.of(args[0]), "chars");
            Files.writeString(root.resolve("program.ix"), """
                def digits(): char { return '9' % '2' }
                def rem(x: char, y: char): char { return x % y }
                def main() {}
                """);
            String name = new IxApi().compile(root.toString(), "program.ix", optimize);
            try (var loader = new URLClassLoader(new java.net.URL[]{root.resolve(".out").toUri().toURL()},
                                                 ExportCharRemainder.class.getClassLoader())) {
                Class<?> program = loader.loadClass(name);
                System.out.println("-- optimize = " + optimize);
                check(program.getMethod("_digits"), '9', '2');
                Method rem = program.getMethod("_rem", char.class, char.class);
                for (char x : UNITS) for (char y : UNITS) check(rem, x, y, x, y);
            }
        }
    }
}
