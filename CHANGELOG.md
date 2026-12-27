# Changelog

## Unreleased

### Added

- [Union normalization](Ixion/Types/Union.lean) — proved that normalization preserves the set of alternatives and produces a unique, duplicate-free form regardless of nesting or order. Repeating normalization leaves the result unchanged. `never` contributes no alternatives and `any` absorbs the whole union.
- [Assignability](Ixion/Types/Assignability.lean) — proved that every resolved type accepts `never`, only `any` accepts `any`, and a source union fits a destination exactly when each alternative fits.
- [Type integration checks](scripts/ExportTypes.java) — compared both Kotlin union factories with Lean on 305 inputs, checked 289 assignments against `TypeRelations.isAssignable`, and tested how the JVM factory handles `java.lang.Object`.
- [Boolean optimization](Ixion/Optimizer/Boolean.lean) — proved that simplifying pure Boolean expressions via Zhegalkin polynomials preserves their values and never increases the number of syntax tree nodes.
- [Numeric conversions](Ixion/Types/Widening.lean) — proved that numeric widening is transitive and that conversion to a normalized numeric union prefers an exact match. Without one, exactly one alternative must accept the source type.
- [Compiler integration](scripts/check-ixion.sh) — added checks for 50 pairs of expressions captured before and after Ixion’s Kotlin Boolean optimizer runs. Lean checks each pair for equivalence under every Boolean assignment and verifies that the output tree is no larger.
- [Continuous integration](.github/workflows/lean.yml) — added proof builds and example checks on pushes and pull requests.

### Integer folding

- [Signed 32-bit arithmetic](Ixion/Optimizer/Integer.lean) — proved that reference folding preserves values and division-by-zero failures without growing the expression tree. Added counterexamples to clamping on overflow.
- Run `./scripts/check-ixion.sh /path/to/ixion --integers` to compare 320 arithmetic cases with the JVM and Ixion. This separate diagnostic exits nonzero on disagreement. At Ixion `c2c2cee`, the model matches the JVM in all cases and detects 39 optimizer discrepancies.

### Expression semantics

- [Closed expression core](Ixion/Semantics/Core.lean) — proved progress, preservation, determinism and termination for typed, loop-free Boolean selection and 32-bit arithmetic. Evaluation can end in a value or an explicit panic or arithmetic failure.
- [Executable type checker and interpreter](Ixion/Semantics/Checker.lean) — proved agreement with declarative typing and step semantics. Checked expressions cannot encounter a dynamic type error. Integer folding preserves the interpreter result, including arithmetic failure.
- [Contextual equivalence](Ixion/Semantics/Boolean.lean) — proved that pure Boolean rewrites and reference integer folding preserve evaluation inside any expression context of the closed core. Added a counterexample to XOR cancellation on failing operands.
