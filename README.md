<div align="center">
  <img src="assets/logo.png" width="500" alt="Ixion planet with a check mark">
  <h1>Ixion Verifier</h1>
  <p>Lean 4 proofs and executable checks for the <a href="https://github.com/ixionlang/ixion">Ixion compiler</a>.</p>
  <a href="https://github.com/k1ngmang/ixion-verifier/actions/workflows/lean.yml"><img src="https://github.com/k1ngmang/ixion-verifier/actions/workflows/lean.yml/badge.svg?branch=main" alt="Lean CI on main"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-4.34.0-3d6ac9" alt="Lean 4.34.0"></a>
  <img src="https://img.shields.io/badge/AI--Assisted-3d6ac9" alt="AI-Assisted">
  <p><a href="#build-and-check">Build</a> · <a href="CHANGELOG.md">Changelog</a> · <a href="LICENSE">License</a></p>
</div>

Ixion Verifier uses Lean to specify how the Ixion language and its compiler should behave. For example, a proof can show that an optimization preserves the result of every expression in its model.

## How it works

The [Lean modules](Ixion/) define language rules, model compiler algorithms and prove properties of those models. The [integration scripts](scripts/) run parts of the Kotlin compiler on selected inputs and check the results against the specification. These checks cover the inputs tested. They do not establish correctness of the entire compiler.

## Build and check

Install [Elan](https://github.com/leanprover/elan#installation), then run these commands from the repository root. Elan picks up the pinned [Lean version](lean-toolchain).

```sh
lake build
lake env lean -DwarningAsError=true Checks.lean
```

The build checks the proofs. [Checks.lean](Checks.lean) runs examples and lists the axioms used by selected theorems.

### Optional compiler integration

With JDK 21 and a local [Ixion checkout](https://github.com/ixionlang/ixion), run the following command. On Linux, set `JAVA_HOME` to your JDK 21 installation first.

```sh
./scripts/check-ixion.sh /path/to/ixion
```
