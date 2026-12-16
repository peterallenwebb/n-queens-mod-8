module
import Queens
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Boundary cases and an axiom allowlist, checked by the default build. -/

open Queens

example : Green97.numQueens 0 = 1 := by decide +kernel
example : Green97.numQueens 5 = 10 := by decide +kernel
example : Green97.numQueens 6 = 4 := by decide +kernel
example : quarters 7 (fun _ => True) = 0 := R_three 1 _
example : quarters 9 (fun _ => True) = 0 := by
  change quarters (4 * 2 + 1) _ = 0
  rw [R_eq, P_two, mul_zero]

#check Queens.four_dvd_numQueens
#check Queens.eight_dvd_numQueens
#check Queens.eight_dvd_white

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Queens.card_solution_eq_numQueens, ``Queens.QH_all, ``Queens.HR,
      ``Queens.phi_phi, ``Queens.four_dvd_quarters, ``Queens.covers_endpoints,
      ``Queens.R_eq, ``Queens.P_two, ``Queens.R_three,
      ``Queens.four_dvd_numQueens, ``Queens.eight_dvd_white, ``Queens.eight_dvd_numQueens] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on the unapproved axiom {ax}"
    logInfo m!"{name} uses {axioms}"
