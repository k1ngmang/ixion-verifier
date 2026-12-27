# Changelog

## Unreleased

### Added

- [Union normalization](Ixion/Types/Union.lean) — proved that normalization preserves the set of alternatives and produces a unique, duplicate-free form regardless of nesting or order. Repeating normalization leaves the result unchanged. `never` contributes no alternatives and `any` absorbs the whole union.
- [Assignability](Ixion/Types/Assignability.lean) — proved that every resolved type accepts `never`, only `any` accepts `any`, and a source union fits a destination exactly when each alternative fits.
- [Type integration checks](scripts/ExportTypes.java) — compared both Kotlin union factories with Lean on 305 inputs, checked 289 assignments against `TypeRelations.isAssignable`, and tested how the JVM factory handles `java.lang.Object`.
- [Boolean optimization](Ixion/Optimizer/Boolean.lean) — proved that simplifying pure Boolean expressions via Zhegalkin polynomials preserves their values and never increases the number of syntax tree nodes.
- [Numeric conversions](Ixion/Types/Widening.lean) — proved that numeric widening is transitive and that conversion to a normalized numeric union prefers an exact match. Without one, exactly one alternative must accept the source type.
- [Recursive inhabitation](Ixion/Matching/Inhabitation.lean) — proved that path-based cycle detection with a conservative depth cutoff retains every type with a finite constructor tree. Compared 512 queries with Kotlin.
- [Enum coverage](Ixion/Matching/Variants.lean) — proved exhaustiveness for finite sums of Boolean products and the safety of skipping constructors with a `never` field.
- [Boolean list patterns](Ixion/Matching/Lists.lean) — proved that nil/cons matching agrees with runtime length and prefix checks. Exhaustiveness for all finite lists reduces to testing through one element beyond the longest prefix.
- [Boolean pattern coverage](Ixion/Matching/Boolean.lean) — proved usefulness, redundancy and exhaustiveness for Boolean pattern matrices of arbitrary width. Exhaustive unguarded rows guarantee a selected branch for any normally returning guards. Compared all 4,608 two-column matrix and query combinations with Kotlin.
- [Compiler integration](scripts/check-ixion.sh) — added checks for 50 pairs of expressions captured before and after Ixion’s Kotlin Boolean optimizer runs. Lean checks each pair for equivalence under every Boolean assignment and verifies that the output tree is no larger.
- [Continuous integration](.github/workflows/lean.yml) — added proof builds and example checks on pushes and pull requests.
