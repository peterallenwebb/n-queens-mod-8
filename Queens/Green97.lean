module
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Modified for Lean 4.36.0. Only the classical definitions and two
-- kernel tests are retained. Source revision and license in NOTICE.
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace Green97

/--
The permutation `σ` of `Fin n` is a placement of $n$ non-attacking queens on the $n \times n$
board, with the queen of row `i` in column `σ i`.

A placement of $n$ queens on an $n \times n$ board has exactly one queen in each row and in each
column, so it is a permutation. Two queens on the same diagonal have the same value of
`σ i - i` or of `σ i + i`, computed in $\mathbb{Z}$.
-/
def IsQueens {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  (Function.Injective fun i : Fin n ↦ ((σ i).val : ℤ) - (i.val : ℤ)) ∧
    Function.Injective fun i : Fin n ↦ ((σ i).val : ℤ) + (i.val : ℤ)

instance {n : ℕ} : DecidablePred (IsQueens (n := n)) := fun σ ↦ by
  unfold IsQueens
  infer_instance

/--
`numQueens n` is $Q(n)$, the number of ways to place $n$ non-attacking queens on an $n \times n$
chessboard (`IsQueens`). For $n = 0$ there is one (empty) placement.
-/
def numQueens (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ IsQueens σ).card
/-- The 4-queens problem has $2$ solutions. -/
theorem numQueens_four : numQueens 4 = 2 := by
  decide +kernel

/-- The 3-queens problem has no solution. -/
theorem numQueens_three : numQueens 3 = 0 := by
  decide +kernel
end Green97
