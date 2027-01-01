#!/usr/bin/env bash
set -euo pipefail
ixion=$(cd "${1:?pass the Ixion checkout directory}" && pwd)
cd "$(dirname "$0")/.."
lake build
if [[ "$(uname)" == Darwin ]]; then
  export JAVA_HOME=$(/usr/libexec/java_home -v 21)
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cat > "$work/classpath.gradle" <<'GRADLE'
rootProject {
    tasks.register('verifierClasspath') {
        dependsOn 'classes'
        doLast { println sourceSets.main.runtimeClasspath.asPath }
    }
}
GRADLE
cp=$(cd "$ixion" && ./gradlew -q -I "$work/classpath.gradle" verifierClasspath)
: "${JAVA_HOME:?set JAVA_HOME to JDK 21}"
if [[ "${2:-}" == "--char-remainder" ]]; then
  "$JAVA_HOME/bin/java" -cp "$cp" scripts/ExportCharRemainder.java "$work" > "$work/CharChecks.lean"
  lake env lean -DwarningAsError=true "$work/CharChecks.lean"
  exit 0
fi
# Opt in separately so existing compiler discrepancies are visible as failures.
if [[ "${2:-}" == "--integers" ]]; then
  "$JAVA_HOME/bin/java" -cp "$cp" scripts/ExportIntegers.java > "$work/IntegerChecks.lean"
  lake env lean -DwarningAsError=true "$work/IntegerChecks.lean" | tee "$work/results"
  if grep -q '^Mismatch:' "$work/results"; then exit 1; fi
  exit 0
fi
"$JAVA_HOME/bin/java" -cp "$cp" scripts/Export.java > "$work/Checks.lean"
lake env lean "$work/Checks.lean"
"$JAVA_HOME/bin/java" -cp "$cp" scripts/ExportCoverage.java > "$work/CoverageChecks.lean"
lake env lean -DwarningAsError=true "$work/CoverageChecks.lean"
"$JAVA_HOME/bin/java" -cp "$cp" scripts/ExportFlow.java > "$work/FlowChecks.lean"
lake env lean -DwarningAsError=true "$work/FlowChecks.lean"
"$JAVA_HOME/bin/java" -cp "$cp" scripts/ExportTypes.java > "$work/TypeChecks.lean"
lake env lean -DwarningAsError=true "$work/TypeChecks.lean"
"$JAVA_HOME/bin/java" -cp "$cp" scripts/ExportStructural.java > "$work/StructuralChecks.lean"
lake env lean -DwarningAsError=true "$work/StructuralChecks.lean"
