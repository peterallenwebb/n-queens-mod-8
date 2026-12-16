module
public import Queens.Four
public import Queens.Pairing

/-!
# Divisibility of the n-queens count by four and eight

`Queens.Four` proves Nielsen's theorem for all n ≥ 6.
The results below strengthen it for odd n ≥ 7.

The orbit arguments and the pairing formula both work with an arbitrary
restriction on the number of queens on white squares. We specialize this
once to an integer count and once to the unrestricted Green 97 count.
-/
@[expose] public section

open CountCatcher.Queens
namespace Queens

theorem eight_dvd_restricted {n : ℕ} (ho : Odd n) (hn : 7 ≤ n) (c : ℕ → Prop) :
    8 ∣ total n c := by
  have qh := QH (n := n) (by omega) c (fun _ hs g => hs.smul ho g)
  exact Nat.modEq_zero_iff_dvd.mp
    (qh.trans ((HR ho hn c).trans (eight_dvd_quarters ho hn c).modEq_zero_nat))

/-- Theorem 2. Square (0,0) is white. The count is zero for out-of-range w. -/
theorem eight_dvd_white {n : ℕ} (ho : Odd n) (hn : 7 ≤ n) (w : ℤ) :
    8 ∣ Nat.card {s : Solution n // ((W s.val).card : ℤ) = w} := by
  let e : {s : Solution n // ((W s.val).card : ℤ) = w} ≃
      {s : Board n // Good (fun k => (k : ℤ) = w) s} :=
    { toFun := fun x => ⟨_, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨_, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact eight_dvd_restricted ho hn _

/-- Theorem 1, stated using the ordinary count from Formal Conjectures. -/
theorem eight_dvd_numQueens {n : ℕ} (ho : Odd n) (hn : 7 ≤ n) :
    8 ∣ Green97.numQueens n := by
  have h := eight_dvd_restricted ho hn (fun _ => True)
  unfold total count Good at h
  simp only [and_true] at h
  rw [← card_solution_eq_numQueens]
  exact h

end Queens
