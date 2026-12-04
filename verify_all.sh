#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
ulimit -s 65520 2>/dev/null || ulimit -s hard
mkdir -p .verification
export LC_ALL=C
export LEAN_NUM_THREADS=1

for project in matmult48 capset8 covering15_9_7 aes_sbox; do
  (
    cd "lean/$project"
    logfile="../../.verification/$project.log"
    : > "$logfile"
    case "$project" in
      matmult48)
        targets="DenominatorObstruction VerifyMatMult Rank49"
        imports="DenominatorObstruction Rank49"
        names="DenominatorObstruction.first_crossed_trace DenominatorObstruction.second_crossed_trace DenominatorObstruction.scaled_certificate DenominatorObstruction.no_integral_trace_pair DenominatorObstruction.pair_gauge Witness.size Witness.certificate"
        ;;
      capset8)
        targets="Cap FunSearch"
        imports="FunSearch"
        names="Instance.cardinality Instance.listed_cardinality Instance.listed_distinct Instance.no_progression"
        ;;
      covering15_9_7)
        targets="Coverage Incumbent"
        imports="Incumbent"
        names="Instance.count_bound Instance.verified Instance.valid_blocks Instance.covers"
        ;;
      aes_sbox)
        targets="Checker Incumbent"
        imports="Incumbent"
        names="Instance.valid_wiring Instance.score Instance.threshold Instance.input_encoding Instance.fips197 Instance.fips197_field"
        ;;
    esac

    echo "=== Verifying $project ==="
    lake env lean --version | grep -F 'version 4.36.0,'

    # Static source audit: forbid escape hatches outside line comments.
    python3 - . <<'PY'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
bad = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe)\b")
for p in sorted(root.glob("*.lean")):
    txt = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.DOTALL)
    txt = "\n".join(line.split("--", 1)[0] for line in txt.splitlines())
    m = bad.search(txt)
    if m:
        raise SystemExit(f"Forbidden token {m.group(0)!r} in {p}")
PY

    # Build each target sequentially on a single thread.
    for target in $targets; do
      lake build "$target" 2>&1 | tee -a "$logfile"
    done

    if grep -Ei '(^|[[:space:]])(warning|error):' "$logfile"; then
      echo "Build warnings or errors detected in $project"
      exit 1
    fi

    # Replay every compiled module in an independent leanchecker process.
    for target in $targets; do
      lake env leanchecker -v "$target"
    done

    # Audit principal endpoint axioms strictly.
    audit_file="../../.verification/${project}_axioms.lean"
    : > "$audit_file"
    for mod in $imports; do
      echo "import $mod" >> "$audit_file"
    done
    for name in $names; do
      echo "#print axioms $name" >> "$audit_file"
    done

    lake env lean -j1 -DwarningAsError=true "$audit_file" | tee "$logfile.axioms"
    python3 - "$logfile.axioms" $names <<'PY'
import pathlib, re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
text = pathlib.Path(sys.argv[1]).read_text()
expected = set(sys.argv[2:])
seen = {}
for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    seen[name] = {d.strip() for d in deps.split(",") if d.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    seen[name] = set()
missing = expected - seen.keys()
if missing:
    raise SystemExit(f"Missing axiom reports: {sorted(missing)}")
for name in sorted(expected):
    extra = seen[name] - allowed
    if extra:
        raise SystemExit(f"Disallowed axioms for {name}: {sorted(extra)}")
print(f"Axiom audit passed for {len(expected)} theorems.")
PY
    echo "Verified $project"
  )
done

echo "All four Lean 4.36.0 projects passed build, leanchecker replay, and axiom audit."
