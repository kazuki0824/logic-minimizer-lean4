#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
audit_log="$(mktemp)"
trap 'rm -f "$audit_log"' EXIT
lake env lean ProofAudit.lean | tee "$audit_log"
if grep -Eq 'sorryAx|Lean[.]ofReduceBool' "$audit_log"; then
  echo "Untrusted proof dependency found in ProofAudit.lean" >&2
  exit 1
fi
lake exe espressoTests "$@"
lake build Tests.Adapters
lake env lean --run AdapterTestMain.lean
