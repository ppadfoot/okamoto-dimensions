#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build Okamoto
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
from pathlib import Path
import re,sys
data=Path(sys.argv[1]).read_text()
names=re.findall(r'^#print axioms (\S+)',Path('Audit.lean').read_text(),re.M)
entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",data)
allowed={'propext','Classical.choice','Quot.sound'}
if sorted(names)!=sorted(name for name,axs in entries) or not names:
    raise SystemExit('Missing or unexpected audit entries')
for name,axs in entries:
    extra=set(a.strip() for a in axs.split(','))-allowed
    if extra:
        raise SystemExit(f'Unexpected axioms in {name}: {extra}')
PY
