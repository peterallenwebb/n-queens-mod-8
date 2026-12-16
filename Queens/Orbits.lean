module
public import Queens.Partial
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Nat.ModEq

@[expose] public section
open CountCatcher.Queens Finset DihedralGroup
open scoped Pointwise
namespace Queens
variable {n : ℕ} {s : Board n} {p q : Cell n}

/-- A free action on a predicate cuts its cardinality into multiples of the group order. -/
theorem free_count {X G : Type} [Finite X] [Group G] [Finite G] (P : X → Prop)
    (f : G → X → X) (closed : ∀ g x, P x → P (f g x))
    (one : ∀ x, P x → f 1 x = x) (mul : ∀ g h x, P x → f (g * h) x = f g (f h x))
    (free : ∀ g x, P x → f g x = x → g = 1) :
    Nat.card G ∣ Nat.card {x // P x} := by
  let _ : MulAction G {x // P x} := {
    smul := fun g x => ⟨f g x.val, closed g x.val x.property⟩
    one_smul := fun x => Subtype.ext (one _ x.property)
    mul_smul := fun g h x => Subtype.ext (mul g h _ x.property) }
  have bot (x : {x // P x}) : MulAction.stabilizer G x = ⊥ := by
    apply bot_unique
    intro g hg
    exact free g _ x.property (congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hg))
  rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd bot), Nat.card_prod]
  exact dvd_mul_left _ _

/-- A common restriction on the number of white queens. -/
def Good (c : ℕ → Prop) (s : Board n) := IsSolution s ∧ c (W s).card
noncomputable def count (P : Board n → Prop) := Nat.card {s // P s}
noncomputable def total (n : ℕ) (c : ℕ → Prop) := count (n := n) (Good c)
noncomputable def halves (n : ℕ) (c : ℕ → Prop) :=
  count (n := n) (fun s => Good c s ∧ H s)
noncomputable def quarters (n : ℕ) (c : ℕ → Prop) :=
  count (n := n) (fun s => Good c s ∧ R s)

theorem count_split (P F : Board n → Prop) :
    count P = count (fun s => P s ∧ F s) + count (fun s => P s ∧ ¬ F s) := by
  classical
  unfold count
  have e (A : Board n → Prop) :
      {s : {s // P s} // A s.val} ≃ {s // P s ∧ A s} :=
    { toFun := fun x => ⟨_, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨_, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr (Equiv.sumCompl (fun s : {s // P s} => F s.val)), Nat.card_sum,
    Nat.card_congr (e F), Nat.card_congr (e (fun s => ¬ F s))]

variable {c : ℕ → Prop}

theorem Good.smul (hs : Good c s) (ho : Odd n) (g : D) : Good c (g • s) := by
  exact ⟨isSolution_smul g hs.1, by rw [W_smul ho, card_smul_finset]; exact hs.2⟩

theorem outside_half (hn : 2 ≤ n) (hs : IsSolution s) (h : ¬ H s)
    (g : D) (e : g • s = s) : g = 1 := by
  have casesD : ∀ d : D, d = 1 ∨ d = half ∨ d * d = half ∨ ∃ i, d = sr i := by decide
  rcases casesD g with hg | rfl | hg | ⟨i, rfl⟩
  · exact hg
  · exact (h e).elim
  · apply (h _).elim
    unfold H
    rw [← hg, mul_smul, e, e]
  · exact (no_reflection_subset hs (Subset.refl s) (hs.1.symm ▸ hn) i e).elim

/-- Removing the half-turn fixed boards leaves a free dihedral action. -/
theorem QH (hn : 2 ≤ n) (c : ℕ → Prop)
    (stable : ∀ (s : Board n), Good c s → ∀ g : D, Good c (g • s)) :
    total n c ≡ halves n c [MOD 8] := by
  have d := free_count (fun s : Board n => Good c s ∧ ¬ H s) (fun (g : D) s => g • s)
    (fun g s h => ⟨stable s h.1 g, fun e => h.2 (by simpa using e.stable g⁻¹)⟩)
    (fun _ _ => one_smul _ _) (fun _ _ _ _ => mul_smul _ _ _)
    (fun g s h => outside_half hn h.1.1 h.2 g)
  rw [DihedralGroup.nat_card] at d
  unfold total halves
  rw [count_split (Good c) H]
  simpa [count] using (Nat.ModEq.refl (count (n := n) (fun s => Good c s ∧ H s))).add d.modEq_zero_nat

abbrev Gamma := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
/-- The first two bits select a symmetry modulo the half turn.
The third bit applies φ before that symmetry. -/
def whiteSym (g : Gamma) : D :=
  if g.toAdd.1 = 0 then (if g.toAdd.2.1 = 0 then 1 else tr)
  else (if g.toAdd.2.1 = 0 then flipRow else turn)
def blackSym (g : Gamma) : D := if g.toAdd.2.2 = 0 then whiteSym g else whiteSym g * flipRow
def move (g : Gamma) (s : Board n) := paint (whiteSym g) (blackSym g) s

theorem move_one (s : Board n) : move 1 s = s := by
  change (1 : D) • W s ∪ (1 : D) • B s = s
  rw [one_smul, one_smul, split_board]

/-- The products need only agree modulo the half turn on each color. -/
theorem move_mul (ho : Odd n) (g j : Gamma) (hs : H s) :
    move (g * j) s = move g (move j s) := by
  have h₁ : ∀ g j : Gamma,
      whiteSym g * whiteSym j = whiteSym (g * j) ∨ whiteSym g * whiteSym j = whiteSym (g * j) * half := by decide
  have h₂ : ∀ g j : Gamma,
      blackSym g * blackSym j = blackSym (g * j) ∨ blackSym g * blackSym j = blackSym (g * j) * half := by decide
  have aux {u v : D} {t : Board n} (e : u = v ∨ u = v * half) (h : H t) :
      v • t = u • t := by
    rcases e with rfl | rfl
    · rfl
    · rw [mul_smul, show half • t = t from h]
  change _ = whiteSym g • W (paint (whiteSym j) (blackSym j) s) ∪
    blackSym g • B (paint (whiteSym j) (blackSym j) s)
  rw [(painted ho _ _ _).1, (painted ho _ _ _).2, ← mul_smul, ← mul_smul]
  exact congrArg₂ (· ∪ ·) (aux (h₁ g j) (H.parts ho hs).1) (aux (h₂ g j) (H.parts ho hs).2)

theorem move_good (ho : Odd n) (g : Gamma) (hs : Good c s) (h : H s) :
    Good c (move g s) := by
  refine ⟨?_, by unfold move; rw [(painted ho _ _ _).1, card_smul_finset]; exact hs.2⟩
  unfold move blackSym
  split
  · unfold paint; rw [← smul_finset_union, split_board]; exact isSolution_smul _ hs.1
  · have he := isSolution_smul (whiteSym g) (phi_solution ho hs.1 h)
    unfold phi paint at *
    rwa [one_smul, smul_finset_union, ← mul_smul] at he

def rot : Gamma := Multiplicative.ofAdd (1, 1, 0)

theorem move_rot (s : Board n) : move rot s = turn • s := by
  change turn • W s ∪ turn • B s = _
  rw [← smul_finset_union, split_board]

theorem move_R (ho : Odd n) (g : Gamma) (hs : H s) : R (move g s) ↔ R s := by
  unfold R
  rw [← move_rot, ← move_mul ho _ _ hs, mul_comm, move_mul ho _ _ hs, move_rot]
  refine ⟨fun e => ?_, fun h => by rw [h]⟩
  have e' := congrArg (move g⁻¹) e
  rwa [← move_mul ho _ _ (hs.stable turn), ← move_mul ho _ _ hs, inv_mul_cancel,
    move_one, move_one] at e'

theorem stabilizer_cases (ho : Odd n) (hn : 7 ≤ n) (hs : IsSolution s)
    (g : Gamma) (e : move g s = s) : g = 1 ∨ g = rot := by
  have casesG : ∀ j : Gamma, j = 1 ∨ j = rot ∨
      (∃ i, whiteSym j = sr i) ∨ (∃ i, blackSym j = sr i) := by decide
  have hw := (painted ho (whiteSym g) (blackSym g) s).1.symm.trans (congrArg W e)
  have hb := (painted ho (whiteSym g) (blackSym g) s).2.symm.trans (congrArg B e)
  rcases casesG g with h | h | ⟨i, h⟩ | ⟨i, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hw
    exact (no_reflection_subset hs (filter_subset White s) (le_trans (by decide) (three_white ho hn hs)) i hw).elim
  · rw [h] at hb
    exact (no_reflection_subset hs (filter_subset _ s) (two_black (by omega) hs) i hb).elim

theorem QH_all (hn : 2 ≤ n) : Green97.numQueens n ≡ halves n (fun _ => True) [MOD 8] := by
  have e : total n (fun _ => True) = Green97.numQueens n := by
    unfold total count Good
    simp only [and_true]
    exact card_solution_eq_numQueens n
  rw [← e]
  exact QH hn _ (fun _ hs g => ⟨isSolution_smul g hs.1, trivial⟩)

/-- Separate the quarter-turn fixed solutions before counting the remaining orbits. -/
theorem halves_split (n : ℕ) (c : ℕ → Prop) :
    halves n c = quarters n c + count (fun s : Board n => (Good c s ∧ H s) ∧ ¬ R s) := by
  have pred : (fun s : Board n => (Good c s ∧ H s) ∧ R s) = (fun s => Good c s ∧ R s) := by
    funext s
    exact propext ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.half_fixed⟩, h.2⟩⟩
  unfold halves quarters
  rw [count_split _ R, pred]

/-- On the half-turn locus away from the quarter-turn locus, Γ acts freely. -/
theorem HR (ho : Odd n) (hn : 7 ≤ n) (c : ℕ → Prop) :
    halves n c ≡ quarters n c [MOD 8] := by
  have d := free_count (fun s : Board n => (Good c s ∧ H s) ∧ ¬ R s) move
    (fun g s h => ⟨⟨move_good ho g h.1.1 h.1.2, H.paint_fixed ho h.1.2 _ _⟩,
      mt (move_R ho g h.1.2).mp h.2⟩)
    (fun s _ => move_one s) (fun g j _ h => move_mul ho g j h.1.2)
    (fun g s h e => (stabilizer_cases ho hn h.1.1.1 g e).resolve_right (fun eg =>
      h.2 (by subst g; rwa [move_rot] at e)))
  have sz : Nat.card Gamma = 8 := by rw [Nat.card_eq_fintype_card]; decide
  rw [sz] at d
  rw [halves_split]
  simpa [count] using (Nat.ModEq.refl (quarters n c)).add d.modEq_zero_nat

/-- On the quarter-turn locus, just the two independent color reflections act freely. -/
theorem four_dvd_quarters (ho : Odd n) (hn : 7 ≤ n) (c : ℕ → Prop) :
    4 ∣ quarters n c := by
  let K := Multiplicative (ZMod 2 × ZMod 2)
  let f : K → Gamma := fun g => Multiplicative.ofAdd (g.toAdd.1, 0, g.toAdd.2)
  have fm : ∀ g j, f (g * j) = f g * f j := by decide +revert
  have fi : ∀ g, f g = 1 ∨ f g = rot → g = 1 := by decide +revert
  have d := free_count (fun s : Board n => Good c s ∧ R s) (fun g => move (f g))
    (fun g s h => ⟨move_good ho _ h.1 h.2.half_fixed, (move_R ho _ h.2.half_fixed).mpr h.2⟩)
    (fun s _ => move_one s)
    (fun g j _ h => by rw [fm]; exact move_mul ho _ _ h.2.half_fixed)
    (fun _ _ h e => fi _ (stabilizer_cases ho hn h.1.1 _ e))
  have sz : Nat.card K = 4 := by rw [Nat.card_eq_fintype_card]; decide
  rw [sz] at d
  exact d

end Queens
