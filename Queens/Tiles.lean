module
public import Queens.Orbits

@[expose] public section
open CountCatcher.Queens Finset
open scoped Pointwise
namespace Queens
variable {m : ℕ}

/-- A pair from 1,..., m, stored with its smaller member first. -/
abbrev Tile (m : ℕ) := {u : Fin (m + 1) × Fin (m + 1) // 0 < u.1.val ∧ u.1.val < u.2.val}
def lo (u : Tile m) := u.val.1.val
def hi (u : Tile m) := u.val.2.val

theorem bounds (u : Tile m) : 0 < lo u ∧ lo u < hi u ∧ hi u ≤ m :=
  ⟨u.property.1, u.property.2, Nat.le_of_lt_succ u.val.2.isLt⟩

theorem tile_ext {u v : Tile m} (e : lo u = lo v) (h : hi u = hi v) : u = v :=
  Subtype.ext (Prod.ext (Fin.ext e) (Fin.ext h))

/-- Disjoint endpoints and disjoint lists of absolute diagonal indices. -/
def Compatible (u v : Tile m) : Prop :=
  lo u ≠ lo v ∧ lo u ≠ hi v ∧ hi u ≠ lo v ∧ hi u ≠ hi v ∧
  lo u + hi u ≠ lo v + hi v ∧ lo u + hi u ≠ hi v - lo v ∧
  hi u - lo u ≠ lo v + hi v ∧ hi u - lo u ≠ hi v - lo v

instance (u v : Tile m) : Decidable (Compatible u v) := by unfold Compatible; infer_instance

abbrev Sq (m : ℕ) := Cell (2 * m + 1)
abbrev Grid (m : ℕ) := Board (2 * m + 1)
def center (m : ℕ) : Sq m := (⟨m, by omega⟩, ⟨m, by omega⟩)

/-- Each orbit away from the axes has a unique queen strictly southeast of center. -/
def anchor (u : Tile m) (o : Bool) : Sq m :=
  let i : Fin (2 * m + 1) := ⟨m + lo u, by have := bounds u; omega⟩
  let j : Fin (2 * m + 1) := ⟨m + hi u, by have := bounds u; omega⟩
  if o then (j, i) else (i, j)

abbrev back : D := DihedralGroup.r 3

def block (u : Tile m) (o : Bool) : Grid m :=
  let p := anchor u o
  {p, turn • p, half • p, back • p}

theorem turn_cell (p : Cell m) : turn • p = (p.2, p.1.rev) := rfl
theorem half_cell (p : Cell m) : half • p = (p.1.rev, p.2.rev) := rfl
theorem back_cell (p : Cell m) : back • p = (p.2.rev, p.1) := rfl

variable {u v : Tile m} {o l : Bool} {p q : Sq m}

theorem mem_block : p ∈ block u o ↔
    p = anchor u o ∨ p = turn • anchor u o ∨ p = half • anchor u o ∨ p = back • anchor u o := by
  simp [block]

theorem anchor_mem (u : Tile m) (o : Bool) : anchor u o ∈ block u o :=
  mem_block.mpr (.inl rfl)

theorem block_turn (hp : p ∈ block u o) : turn • p ∈ block u o := by
  rcases mem_block.mp hp with rfl | rfl | rfl | rfl <;>
    simp only [mem_block, ← mul_smul, show turn * turn = half by decide,
      show turn * half = back by decide, show turn * back = 1 by decide, one_smul] <;> tauto

theorem block_rot (hp : p ∈ block u o) (i : ZMod 4) :
    (DihedralGroup.r i : D) • p ∈ block u o := by
  rcases four_cases i with rfl | rfl | rfl | rfl
  · simpa using hp
  · exact block_turn hp
  · rw [show (DihedralGroup.r 2 : D) = turn * turn by decide, mul_smul]
    exact block_turn (block_turn hp)
  · rw [show (DihedralGroup.r 3 : D) = turn * (turn * turn) by decide, mul_smul, mul_smul]
    exact block_turn (block_turn (block_turn hp))

theorem to_anchor (hp : p ∈ block u o) :
    ∃ i, (DihedralGroup.r i : D) • p = anchor u o := by
  rcases mem_block.mp hp with rfl | rfl | rfl | rfl
  · exact ⟨0, one_smul _ _⟩
  · exact ⟨3, by rw [← mul_smul, show back * turn = 1 by decide, one_smul]⟩
  · exact ⟨2, by rw [← mul_smul, show half * half = 1 by decide, one_smul]⟩
  · exact ⟨1, by rw [← mul_smul, show turn * back = 1 by decide, one_smul]⟩

theorem block_card (u : Tile m) (o : Bool) : (block u o).card = 4 := by
  have := bounds u
  apply card_eq_four.mpr
  refine ⟨anchor u o, turn • anchor u o, half • anchor u o, back • anchor u o,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    cases o <;> simp [turn_cell, half_cell, back_cell, anchor, Prod.ext_iff, Fin.ext_iff, Fin.val_rev] <;> omega

theorem anchor_unique (h : anchor u o ∈ block v l) : u = v ∧ o = l := by
  have hu := bounds u
  have hv := bounds v
  rcases mem_block.mp h with h | h | h | h <;> cases o <;> cases l <;>
    simp [turn_cell, half_cell, back_cell, anchor, Prod.ext_iff, Fin.ext_iff, Fin.val_rev] at h ⊢ <;>
    first | omega | apply tile_ext <;> omega

theorem center_safe (hp : p ∈ block u o) : ¬ Attack (center m) p := by
  have := bounds u
  rcases mem_block.mp hp with rfl | rfl | rfl | rfl <;> cases o <;>
    simp only [Attack, turn_cell, half_cell, back_cell, anchor, center, Fin.ext_iff, Fin.val_rev,
      ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem block_safe (hp : p ∈ block u o) (hq : q ∈ block u o) (ha : Attack p q) : p = q := by
  obtain ⟨i, hi⟩ := to_anchor hp
  apply MulAction.injective (DihedralGroup.r i : D)
  dsimp only
  have hab := (attack_smul (DihedralGroup.r i : D) _ _).mpr ha
  rw [hi] at hab ⊢
  have := bounds u
  rcases mem_block.mp (block_rot hq i) with e | e | e | e <;> rw [e] at hab ⊢
  all_goals cases o <;>
    simp only [Attack, turn_cell, half_cell, back_cell, anchor, Fin.ext_iff, Fin.val_rev,
      ite_true, ite_false, Bool.false_eq_true] at hab <;> omega

set_option maxHeartbeats 1200000 in
/-- A representative of one orbit misses the other orbit precisely when
the four positive row labels and the four absolute diagonal labels are distinct. -/
theorem compatible_iff (u v : Tile m) (o l : Bool) :
    Compatible u v ↔ ∀ q ∈ block v l, ¬ Attack (anchor u o) q := by
  have hu := bounds u
  have hv := bounds v
  cases o <;> cases l <;>
    simp only [Compatible, block, forall_mem_insert, mem_singleton, forall_eq,
      Attack, turn_cell, half_cell, back_cell, anchor, Fin.ext_iff, Fin.val_rev,
      ite_true, ite_false, Bool.false_eq_true] <;>
    constructor <;> intro h <;> repeat' apply And.intro
  all_goals omega

theorem cross_safe (h : Compatible u v) (hp : p ∈ block u o) (hq : q ∈ block v l) :
    ¬ Attack p q := by
  intro ha
  obtain ⟨i, hi⟩ := to_anchor hp
  have hab := (attack_smul (DihedralGroup.r i : D) _ _).mpr ha
  rw [hi] at hab
  exact (compatible_iff u v o l).mp h _ (block_rot hq i) hab

end Queens
