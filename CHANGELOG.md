# Changelog

## Unreleased

### Added

- [Boolean optimization](Ixion/Optimizer/Boolean.lean) — proved that simplifying pure Boolean expressions via Zhegalkin polynomials preserves their values and never increases the number of syntax tree nodes.
- [Numeric conversions](Ixion/Types/Widening.lean) — proved that numeric widening is transitive and that conversion to a normalized numeric union prefers an exact match. Without one, exactly one alternative must accept the source type.
- [Compiler integration](scripts/check-ixion.sh) — added checks for 50 pairs of expressions captured before and after Ixion’s Kotlin Boolean optimizer runs. Lean checks each pair for equivalence under every Boolean assignment and verifies that the output tree is no larger.
- [Continuous integration](.github/workflows/lean.yml) — added proof builds and example checks on pushes and pull requests.
