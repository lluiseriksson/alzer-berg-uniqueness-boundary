#!/usr/bin/env bash
set -euo pipefail

echo "=== Layer 1: Zero-float exact-Q & 512-bit FLINT/Arb ==="
python verify/verify_zero_float.py

echo "=== Layer 2: Independent 55-digit mpmath & quadrature ==="
python verify/hp_check.py

echo "=== Layer 3: Adversarial pytest (-W error) ==="
PYTHONPATH=. pytest -v -W error tests/test_verification.py

echo "=== Layer 4: Pure-Init Lean 4.36.0 build & axiom audit ==="
(
  cd lean
  lake build
  AUDIT_OUT="$(lake env lean -DwarningAsError=true AuditAxioms.lean)"
  echo "$AUDIT_OUT"
  if echo "$AUDIT_OUT" | grep -qE "Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler|sorryAx"; then
    echo "FORBIDDEN AXIOM DETECTED"
    exit 1
  fi
)

echo "=== Layer 5: LaTeX compilation & zero-warning audit ==="
(
  cd paper
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  if grep -E "Warning|Overfull|Underfull" main.log; then
    echo "LATEX WARNINGS OR OVERFLOWS DETECTED"
    exit 1
  fi
)

echo "ALL_5_LAYERS_PASS"
