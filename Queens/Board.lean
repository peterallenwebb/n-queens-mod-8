module
/-
Copyright 2026 Johannes K. Fichte and Stefan Szeider
Licensed under Apache 2.0. See LICENSE and NOTICE.
Modified for Lean 4.36.0. Extracted the geometric portion of QueensSym,
omitting the SAT encoding and counting certificates.
-/
public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
@[expose] public section

open scoped Pointwise

namespace CountCatcher.Queens

variable {n : ℕ}

/-! ## The symmetries of the board -/

/-- A symmetry of the board as `(t, u, w)`: transpose if `t`, then reverse the row index if `u`
    and the column index if `w`. -/
abbrev BoardSym := Bool × Bool × Bool

def BoardSym.apply (s : BoardSym) (p : Fin n × Fin n) : Fin n × Fin n :=
  let q := if s.1 then (p.2, p.1) else p
  (if s.2.1 then q.1.rev else q.1, if s.2.2 then q.2.rev else q.2)

/-- Composition: `(s.comp t).apply = s.apply ∘ t.apply`. -/
def BoardSym.comp (s t : BoardSym) : BoardSym :=
  (s.1 != t.1, s.2.1 != (if s.1 then t.2.2 else t.2.1), s.2.2 != (if s.1 then t.2.1 else t.2.2))

theorem BoardSym.apply_comp (s t : BoardSym) (p : Fin n × Fin n) :
    (s.comp t).apply p = s.apply (t.apply p) := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨d, e, f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [BoardSym.apply, BoardSym.comp]

/-- The elements of `DihedralGroup 4` as board symmetries: `r i` is `i` quarter turns
    `(r, c) ↦ (c, n - 1 - r)`, and `sr i` is `r i` followed by `(r, c) ↦ (r, n - 1 - c)`. -/
def symOf : DihedralGroup 4 → BoardSym
  | .r i => match i.val with
    | 0 => (false, false, false)
    | 1 => (true, false, true)
    | 2 => (false, true, true)
    | _ => (true, true, false)
  | .sr i => match i.val with
    | 0 => (false, false, true)
    | 1 => (true, false, false)
    | 2 => (false, true, false)
    | _ => (true, true, true)

theorem symOf_mul : ∀ g h : DihedralGroup 4, symOf (g * h) = (symOf g).comp (symOf h) := by
  decide

instance : MulAction (DihedralGroup 4) (Fin n × Fin n) where
  smul g p := (symOf g).apply p
  one_smul p := by
    show (symOf 1).apply p = p
    rw [show symOf 1 = (false, false, false) from rfl]
    simp [BoardSym.apply]
  mul_smul g h p := by
    show (symOf (g * h)).apply p = (symOf g).apply ((symOf h).apply p)
    rw [symOf_mul, BoardSym.apply_comp]

theorem smul_def (g : DihedralGroup 4) (p : Fin n × Fin n) : g • p = (symOf g).apply p := rfl

/-- `r 1` is the quarter turn. -/
theorem r_one_smul (p : Fin n × Fin n) : (DihedralGroup.r 1 : DihedralGroup 4) • p = (p.2, p.1.rev) :=
  rfl

/-- `sr 0` is the reflection that reverses the columns. -/
theorem sr_zero_smul (p : Fin n × Fin n) :
    (DihedralGroup.sr 0 : DihedralGroup 4) • p = (p.1, p.2.rev) :=
  rfl

/-! ## Solutions as sets of cells -/

/-- Two cells in a common row, column, diagonal or anti-diagonal. -/
def Attack (p q : Fin n × Fin n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ (p.1 : ℕ) + q.2 = q.1 + p.2 ∨ (p.1 : ℕ) + p.2 = q.1 + q.2

/-- An n-queens solution: `n` cells, no two of which attack each other. -/
def IsSolution (s : Finset (Fin n × Fin n)) : Prop :=
  s.card = n ∧ ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ Attack p q

/-- The n-queens solutions. -/
abbrev Solution (n : ℕ) := {s : Finset (Fin n × Fin n) // IsSolution s}

theorem BoardSym.attack_apply (s : BoardSym) (p q : Fin n × Fin n) :
    Attack (s.apply p) (s.apply q) ↔ Attack p q := by
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := p
  obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := q
  obtain ⟨a, b, c⟩ := s
  cases a <;> cases b <;> cases c <;>
    simp only [Attack, BoardSym.apply, Fin.ext_iff, Fin.val_rev, ite_true, ite_false,
      Bool.false_eq_true] <;> omega

theorem attack_smul (g : DihedralGroup 4) (p q : Fin n × Fin n) :
    Attack (g • p) (g • q) ↔ Attack p q := BoardSym.attack_apply _ p q

theorem isSolution_smul (g : DihedralGroup 4) {s : Finset (Fin n × Fin n)} (h : IsSolution s) :
    IsSolution (g • s) := by
  refine ⟨by rw [Finset.card_smul_finset]; exact h.1, ?_⟩
  intro p hp q hq hpq
  obtain ⟨p', hp', rfl⟩ := Finset.mem_smul_finset.1 hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_smul_finset.1 hq
  rw [attack_smul]
  exact h.2 p' hp' q' hq' fun h' => hpq (h' ▸ rfl)

/-- The dihedral group moves every queen of a solution. -/
instance : MulAction (DihedralGroup 4) (Solution n) where
  smul g s := ⟨g • s.1, isSolution_smul g s.2⟩
  one_smul s := Subtype.ext (one_smul _ s.1)
  mul_smul g h s := Subtype.ext (mul_smul g h s.1)

theorem coe_smul_solution (g : DihedralGroup 4) (s : Solution n) : (g • s).1 = g • s.1 := rfl
end CountCatcher.Queens
