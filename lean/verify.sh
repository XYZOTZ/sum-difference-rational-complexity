#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p .lake/build/lib/lean
while IFS= read -r m; do
  [[ -n "$m" ]] || continue
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$m.olean" "$m.lean"
done < MODULE-ORDER.txt
lake env lean -DwarningAsError=true AuditClaims.lean | tee axioms.log
lake env leanchecker --fresh -v SlopesVerified | tee kernel.log
