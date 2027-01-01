# Changelog

## Unreleased

### Added

- [Generic substitution](Ixion/Types/Substitution.lean) — proved identity, composition, owner isolation and preservation of assignment under resolved simultaneous substitutions for non-union types.
- [Structural types](Ixion/Types/Structural.lean) — proved invariance of lists, tuples, functions and generic applications in the non-union fragment. Parameter identity uses the declaring owner and index. Unresolved components block assignment even across `never` and `any`.
- [Union normalization](Ixion/Types/Union.lean) — proved that normalization preserves the set of alternatives and produces a unique, duplicate-free form regardless of nesting or order. Repeating normalization leaves the result unchanged. `never` contributes no alternatives and `any` absorbs the whole union.
- [Assignability](Ixion/Types/Assignability.lean) — proved that every resolved type accepts `never`, only `any` accepts `any`, and a source union fits a destination exactly when each alternative fits.
- [Type integration checks](scripts/ExportTypes.java) — compared both Kotlin union factories with Lean on 305 inputs, checked 289 assignments against `TypeRelations.isAssignable`, and tested how the JVM factory handles `java.lang.Object`.
- [Boolean optimization](Ixion/Optimizer/Boolean.lean) — proved that simplifying pure Boolean expressions via Zhegalkin polynomials preserves their values and never increases the number of syntax tree nodes.
- [Union substitution](Ixion/Types/UnionSubstitution.lean) — proved that normalizing before substitution preserves the result. Exact alternatives remain assignable, but replacing `T` with `double` in `T | float` makes an implicit conversion from `int` ambiguous.
- [Numeric conversions](Ixion/Types/Widening.lean) — proved that numeric widening is transitive and that conversion to a normalized numeric union prefers an exact match. Without one, exactly one alternative must accept the source type.
- [Boolean list patterns](Ixion/Matching/Lists.lean) — proved that nil/cons matching agrees with runtime length and prefix checks. Exhaustiveness for all finite lists reduces to testing through one element beyond the longest prefix.
- [Boolean pattern coverage](Ixion/Matching/Boolean.lean) — proved usefulness, redundancy and exhaustiveness for Boolean pattern matrices of arbitrary width. Exhaustive unguarded rows guarantee a selected branch for any normally returning guards. Compared all 4,608 two-column matrix and query combinations with Kotlin.
- [Compiler integration](scripts/check-ixion.sh) — added checks for 50 pairs of expressions captured before and after Ixion’s Kotlin Boolean optimizer runs. Lean checks each pair for equivalence under every Boolean assignment and verifies that the output tree is no larger.
- [Control flow](Ixion/Semantics/ControlFlow.lean) — proved that a statement marked as exiting cannot fall through when `never` expressions do not return normally. Compared 910 decisions with Kotlin.
- [Continuous integration](.github/workflows/lean.yml) — added proof builds and example checks on pushes and pull requests.

### Integer folding

- [Signed 32-bit arithmetic](Ixion/Optimizer/Integer.lean) — proved that reference folding preserves values and division-by-zero failures without growing the expression tree. Added counterexamples to clamping on overflow.
- Run `./scripts/check-ixion.sh /path/to/ixion --integers` to compare 320 arithmetic cases with the JVM and Ixion. This separate diagnostic exits nonzero on disagreement. At Ixion `c2c2cee`, the model matches the JVM in all cases and detects 39 optimizer discrepancies.

### JVM character arithmetic

- [Character remainder](Ixion/Codegen/CharRemainder.lean) — proved that signed JVM `IREM` on zero-extended UTF-16 code units agrees with unsigned 16-bit remainder, including failure on a zero divisor.
- Run `./scripts/check-ixion.sh /path/to/ixion --char-remainder` to compare 290 JVM executions with Lean. Each optimization mode checks a literal expression and all pairs of 12 code units. The check detects the missing instruction at Ixion `74fa982` and passes at `b8d933c`.
