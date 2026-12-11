module
public import Queens.Tiles

@[expose] public section
open CountCatcher.Queens Finset
open scoped Pointwise
namespace Queens
variable {m : ℕ}

variable {t : Finset (Tile m)} {u : Tile m} {o : Bool} {p q : Sq m}

/-- The pairs have no repeated endpoints or diagonal indices. -/
def Separate (t : Finset (Tile m)) := ∀ u ∈ t, ∀ v ∈ t, u ≠ v → Compatible u v

def assemble (t : Finset (Tile m)) (f : ↥t → Bool) : Grid m :=
  insert (center m) (t.attach.biUnion fun u => block u.val (f u))

theorem mem_assemble {f : ↥t → Bool} :
    p ∈ assemble t f ↔ p = center m ∨ ∃ u : ↥t, p ∈ block u.val (f u) := by
  simp [assemble]

theorem center_ne (hp : p ∈ block u o) : p ≠ center m := by
  intro h
  subst p
  exact center_safe hp (.inl rfl)

theorem anchor_assemble {f : ↥t → Bool} :
    anchor u o ∈ assemble t f ↔ ∃ h : u ∈ t, f ⟨u, h⟩ = o := by
  rw [mem_assemble, or_iff_right (center_ne (anchor_mem u o))]
  constructor
  · rintro ⟨⟨v, hv⟩, h⟩
    obtain ⟨rfl, he⟩ := anchor_unique h
    exact ⟨hv, he.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨u, h⟩, anchor_mem _ _⟩

theorem blocks_disjoint (ht : Separate t) (f : ↥t → Bool) :
    (↑t.attach : Set ↥t).PairwiseDisjoint (fun u => block u.val (f u)) := by
  intro u _ v _ hne
  exact disjoint_left.mpr fun _ hp hq =>
    cross_safe (ht _ u.property _ v.property (fun e => hne (Subtype.ext e))) hp hq (.inl rfl)

theorem center_out (f : ↥t → Bool) :
    center m ∉ t.attach.biUnion (fun u => block u.val (f u)) := by
  intro h
  obtain ⟨_, _, hp⟩ := mem_biUnion.mp h
  exact center_ne hp rfl

theorem assemble_card (ht : Separate t) (f : ↥t → Bool) :
    (assemble t f).card = 4 * t.card + 1 := by
  rw [assemble, card_insert_of_notMem (center_out f), card_biUnion (blocks_disjoint ht f)]
  simp [block_card, Nat.mul_comm]

theorem assemble_safe (ht : Separate t) (sz : 2 * t.card = m) (f : ↥t → Bool) :
    IsSolution (assemble t f) := by
  refine ⟨by rw [assemble_card ht]; omega, ?_⟩
  intro p hp q hq hne ha
  rcases mem_assemble.mp hp with rfl | ⟨u, hu⟩ <;> rcases mem_assemble.mp hq with rfl | ⟨v, hv⟩
  · exact hne rfl
  · exact center_safe hv ha
  · apply center_safe hu
    unfold Attack at *
    omega
  · by_cases e : u = v
    · subst v; exact hne (block_safe hu hv ha)
    · exact cross_safe (ht _ u.property _ v.property (fun h => e (Subtype.ext h))) hu hv ha

theorem assemble_R (f : ↥t → Bool) : R (assemble t f) := by
  apply eq_of_subset_of_card_le _ (by rw [card_smul_finset])
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_smul_finset.mp hp
  apply mem_assemble.mpr
  rcases mem_assemble.mp hq with rfl | ⟨u, hu⟩
  · left; simp [turn_cell, center, Fin.ext_iff, Fin.val_rev]; omega
  · exact .inr ⟨u, block_turn hu⟩

/-- The orientation changes no colors. -/
def whiteCount (t : Finset (Tile m)) : ℕ :=
  (∑ u ∈ t, if (lo u + hi u) % 2 = 0 then 4 else 0) + 1

theorem white_block (u : Tile m) (o : Bool) :
    (W (block u o)).card = if (lo u + hi u) % 2 = 0 then 4 else 0 := by
  have hc (p : Sq m) (hp : p ∈ block u o) : White p ↔ (lo u + hi u) % 2 = 0 := by
    obtain ⟨i, hi'⟩ := to_anchor hp
    rw [← white_smul (show Odd (2 * m + 1) from ⟨m, rfl⟩) (DihedralGroup.r i) p, hi']
    cases o <;> simp [White, anchor] <;> omega
  split
  · rename_i h
    rw [W, filter_true_of_mem (fun p hp => (hc p hp).mpr h), block_card]
  · rename_i h
    exact card_eq_zero.mpr (filter_false_of_mem fun p hp => mt (hc p hp).mp h)

theorem assemble_white (ht : Separate t) (f : ↥t → Bool) :
    (W (assemble t f)).card = whiteCount t := by
  have hc : White (center m) := by simp [White, center]; omega
  have hd : (↑t.attach : Set ↥t).PairwiseDisjoint (fun u => W (block u.val (f u))) :=
    fun i hi j hj hne => Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (blocks_disjoint ht f hi hj hne)
  unfold W at hd
  rw [W, assemble, filter_insert, ite_eq_left hc, card_insert_of_notMem
    (fun h => center_out f (mem_filter.mp h).1), filter_biUnion, card_biUnion hd]
  unfold whiteCount
  rw [← sum_attach t]
  exact congrArg (· + 1) (sum_congr rfl (fun u _ => white_block u.val (f u)))

end Queens
