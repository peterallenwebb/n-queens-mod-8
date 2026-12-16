#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Queens
# Replay the same dependency closure in the Lean kernel and in Nanoda.
proofs=.lake/proofs.ndjson
lake env leanexport Queens -- \
  Queens.card_solution_eq_numQueens Queens.QH_all Queens.HR \
  Queens.phi_phi Queens.four_dvd_quarters Queens.covers_endpoints \
  Queens.R_eq Queens.P_two Queens.R_three \
  Queens.four_dvd_numQueens Queens.eight_dvd_white Queens.eight_dvd_numQueens > "$proofs"
lake env leanchecker --from-export "$proofs"
"$(lean --print-prefix)/bin/nanoda_bin" scripts/nanoda.json < "$proofs"
