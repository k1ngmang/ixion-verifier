<div align="center">
  <img src="assets/logo.png" width="500" alt="Ixion planet with a check mark">
  <h1>Ixion Verifier</h1>
  <p>Lean 4 proofs and executable checks for the <a href="https://github.com/ixionlang/ixion">Ixion compiler</a>.</p>
  <a href="https://github.com/k1ngmang/ixion-verifier/actions/workflows/lean.yml"><img src="https://github.com/k1ngmang/ixion-verifier/actions/workflows/lean.yml/badge.svg?branch=main" alt="Lean CI on main"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-4.34.0-3d6ac9" alt="Lean 4.34.0"></a>
  <img src="https://img.shields.io/badge/AI--Assisted-3d6ac9" alt="AI-Assisted">
  <p><a href="#build-and-check">Build</a> · <a href="#architecture">Architecture</a> · <a href="#check-the-kotlin-optimizer">Kotlin integration</a></p>
</div>

Ixion Verifier proves that a model of Ixion’s Boolean optimizer preserves the value of every pure Boolean expression and never increases its node count. It also formalizes how the type checker selects a numeric conversion when assigning a value to a union.

## Build and check

Install [Elan](https://github.com/leanprover/elan#installation) and run the following commands from the repository root. Elan selects the version in [lean-toolchain](lean-toolchain). The proofs use only Lean’s standard library.

```sh
lake build
lake env lean -DwarningAsError=true Checks.lean
```

The first command checks the proofs imported by [Ixion.lean](Ixion.lean). The second checks concrete rewrites and prints the axioms used by the main theorems. The [Lean workflow](.github/workflows/lean.yml) runs on pushes and pull requests. The Kotlin integration runs separately.

## Architecture

### Boolean optimization

[Boolean.lean](Ixion/Optimizer/Boolean.lean) defines an expression tree and an evaluator. Each variable reads a fixed Boolean value from an environment. The model covers literals, variables, negation, AND, OR, XOR, equality and inequality.

| Stage | Operation | Guarantee |
| --- | --- | --- |
| Normalize | Convert the expression to a Zhegalkin polynomial. Equal terms cancel under XOR. | `normalize_correct` |
| Emit | Rebuild each monomial with AND and join the terms with XOR. | `emit_correct` |
| Choose | Compare the direct expression with the negation of its complement. Keep the input unless the chosen expression is smaller. | `optimize_correct`, `optimize_size` |
| Traverse | Rewrite children before their parent. A predicate can veto any local rewrite. | `rewrite_correct`, `rewrite_size` |

For example, `(a ^ b) ^ a` reduces to `b` because the two occurrences of `a` cancel. [Checks.lean](Checks.lean) checks this result and other examples, including a traversal with a size limit.

### Numeric conversions

[Widening.lean](Ixion/Types/Widening.lean) orders numeric types as `char → int → float → double`. An exact union member takes precedence. Otherwise, exactly one member must accept the source through widening.

For example, `float` selects the exact member of `float | double`. An `int` can widen to either member, so the compiler rejects the ambiguous conversion. The proofs cover target selection for normalized numeric unions. Rounding and overflow are outside this model.

## Check the Kotlin optimizer

This optional check requires JDK 21 and a local [Ixion checkout](https://github.com/ixionlang/ixion) with its Gradle wrapper. On Linux, set `JAVA_HOME` to your JDK 21 installation. On macOS, the script selects JDK 21 automatically.

```sh
./scripts/check-ixion.sh /path/to/ixion
```

The [script](scripts/check-ixion.sh) builds Ixion with Gradle. [Export.java](scripts/Export.java) records each typed expression before and after calling Kotlin’s `BooleanAlgebraVisitor.rewriteExpression`. It generates Lean goals for 50 pairs, including 48 expressions from a fixed seed and a nine-variable expression that exceeds the optimizer’s variable limit.

Lean checks each pair for equal values under **every Boolean assignment** and verifies that the output tree is no larger. A failed check exits with a nonzero status.

### Scope of the evidence

The general proofs apply to the Lean model. Kotlin uses bit masks and explicit resource limits, while Lean uses lists of variable indices and a predicate that can skip a rewrite. The two implementations can produce different trees with the same meaning.

The integration check relies on the Java exporter to translate both trees faithfully. It covers the sampled Kotlin rewrites. Calls with side effects, JVM code generation and whole-program correctness remain outside the proofs.

## License

See [LICENSE](LICENSE) for the GNU General Public License, version 3.
