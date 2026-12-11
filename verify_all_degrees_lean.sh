#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
target=PakStokes.AllD.PakStokesAllDUnconditional
name=CubicTheta.AllD.chowla_chowla_all_degrees
# A populated checkout can be verified without network access.
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  lake exe cache get
fi
lake --offline build "+$target"
report=$(printf 'import %s\n#check @%s\n#print axioms %s\n' "$target" "$name" "$name" |
  lake --offline env lean --stdin)
printf '%s\n' "$report"
grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report"
ulimit -s 65520
# Replay the local import closure in dependency order, one process per module.
modules=$(python3 - "$target" <<'PY'
from pathlib import Path
import re
import sys

seen = set()
def visit(name):
    source = Path(*name.split(".")).with_suffix(".lean")
    if name in seen or not source.is_file():
        return
    seen.add(name)
    code = re.sub(r"/-.*?-/", "", source.read_text(), flags=re.S)
    for child in re.findall(r"^(?:public )?import (?:all )?([\w.]+)", code, re.M):
        visit(child)
    print(name)
visit(sys.argv[1])
PY
)
while IFS= read -r module; do
  printf 'Checking %s\n' "$module"
  lake --offline env leanchecker "$module"
done <<< "$modules"
