module
public import Queens.Board
public import Queens.Green97
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! The row and column projections identify the two upstream models. -/
@[expose] public section

open CountCatcher.Queens Finset
namespace Queens
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Finset (Cell n)
variable {n : ℕ} {s : Board n} {p q : Cell n}

theorem unique (hs : IsSolution s) (hp : p ∈ s) (hq : q ∈ s) (ha : Attack p q) :
    p = q := by
  by_contra h
  exact hs.2 p hp q hq h ha

noncomputable def rows (hs : IsSolution s) : ↥s ≃ Fin n :=
  Equiv.ofBijective (fun p => p.val.1) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun p q e => Subtype.ext (unique hs p.property q.property (.inl e)), by simp [hs.1]⟩

noncomputable def cols (hs : IsSolution s) : ↥s ≃ Fin n :=
  Equiv.ofBijective (fun p => p.val.2) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun p q e => Subtype.ext (unique hs p.property q.property (.inr (.inl e))), by simp [hs.1]⟩

noncomputable def perm (hs : IsSolution s) : Equiv.Perm (Fin n) :=
  (rows hs).symm.trans (cols hs)

theorem perm_mem (hs : IsSolution s) (i : Fin n) : (i, perm hs i) ∈ s := by
  have e : ((rows hs).symm i).val.1 = i := (rows hs).apply_symm_apply _
  exact (show ((rows hs).symm i).val = (i, perm hs i) from Prod.ext e rfl) ▸
    ((rows hs).symm i).property

theorem perm_safe (hs : IsSolution s) : Green97.IsQueens (perm hs) := by
  constructor <;> intro i j h <;> apply congrArg Prod.fst
    (unique hs (perm_mem hs i) (perm_mem hs j) ?_)
  · right; right; left; dsimp at *; omega
  · right; right; right; dsimp at *; omega

theorem graph_safe (σ : Equiv.Perm (Fin n)) (hσ : Green97.IsQueens σ) :
    IsSolution (univ.image fun i => (i, σ i)) := by
  constructor
  · rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
    simp
  intro p hp q hq hne h
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hq
  apply hne
  suffices i = j by rw [this]
  rcases h with h | h | h | h
  · exact h
  · exact σ.injective h
  · apply hσ.1; dsimp at *; omega
  · apply hσ.2; dsimp at *; omega

noncomputable def solutionEquiv (n : ℕ) :
    Solution n ≃ {σ : Equiv.Perm (Fin n) // Green97.IsQueens σ} where
  toFun S := ⟨perm S.2, perm_safe S.2⟩
  invFun σ := ⟨_, graph_safe σ.1 σ.2⟩
  left_inv S := by
    apply Subtype.ext
    change univ.image (fun i => (i, perm S.2 i)) = S.val
    ext p
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact perm_mem S.2 i
    · intro hp
      exact ⟨p.1, unique S.2 (perm_mem S.2 _) hp (.inl rfl)⟩
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have h := mem_image.mp (perm_mem (graph_safe σ.1 σ.2) i)
    obtain ⟨j, _, e⟩ := h
    obtain rfl : j = i := congrArg Prod.fst e
    exact (congrArg Prod.snd e).symm

theorem card_solution_eq_numQueens (n : ℕ) :
    Nat.card (Solution n) = Green97.numQueens n := by
  rw [Nat.card_congr (solutionEquiv n), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl
end Queens
