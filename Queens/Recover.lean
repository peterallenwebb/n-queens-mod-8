module
public import Queens.Assemble

@[expose] public section
open CountCatcher.Queens Finset
open scoped Pointwise
namespace Queens
variable {m : ℕ}

variable {s : Grid m} {p : Sq m} {u : Tile m} {o : Bool}

theorem center_mem (hs : IsSolution s) (hr : R s) : center m ∈ s := by
  have hp := perm_mem hs (center m).1
  generalize perm hs (center m).1 = j at hp
  have e := unique hs hp (moved_mem hr.half_fixed hp) (.inl (by
    simp [half_cell, center, Fin.ext_iff, Fin.val_rev]; omega))
  have ej := congrArg Prod.snd e
  have h : j = (center m).2 := by
    change j = j.rev at ej
    simp only [center, Fin.ext_iff, Fin.val_rev] at ej ⊢
    omega
  rw [h] at hp
  exact hp

theorem block_subset (hr : R s) (ha : anchor u o ∈ s) : block u o ⊆ s := by
  intro p hp
  rcases mem_block.mp hp with rfl | rfl | rfl | rfl
  · exact ha
  · exact moved_mem hr ha
  · exact moved_mem hr.half_fixed ha
  · rw [show back = turn * half by decide, mul_smul]
    exact moved_mem hr (moved_mem hr.half_fixed ha)

private theorem southeast (hs : IsSolution s) (hr : R s) (hp : p ∈ s)
    (hx : m < p.1.val) (hy : m < p.2.val) : ∃ (u : Tile m) (o : Bool), p = anchor u o := by
  have hne : p.1.val ≠ p.2.val := by
    intro h
    have e := unique hs hp (center_mem hs hr) (.inr (.inr (.inl (by simp [center, h, Nat.add_comm]))))
    subst p; exact lt_irrefl _ hx
  let x : Fin (m + 1) := ⟨p.1.val - m, by omega⟩
  let y : Fin (m + 1) := ⟨p.2.val - m, by omega⟩
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨⟨(x, y), by dsimp [x, y]; omega⟩, false, ?_⟩
    simp [anchor, lo, hi, x, y, Prod.ext_iff, Fin.ext_iff]; omega
  · refine ⟨⟨(y, x), by dsimp [x, y]; omega⟩, true, ?_⟩
    simp [anchor, lo, hi, x, y, Prod.ext_iff, Fin.ext_iff]; omega

theorem covered (hs : IsSolution s) (hr : R s) (hp : p ∈ s) (hc : p ≠ center m) :
    ∃ (u : Tile m) (o : Bool), anchor u o ∈ s ∧ p ∈ block u o := by
  have hx : p.1.val ≠ m := fun e => hc (unique hs hp (center_mem hs hr) (.inl (Fin.ext e)))
  have hy : p.2.val ≠ m := fun e => hc (unique hs hp (center_mem hs hr) (.inr (.inl (Fin.ext e))))
  rcases lt_or_gt_of_ne hx with x | x <;> rcases lt_or_gt_of_ne hy with y | y
  · have h := moved_mem hr.half_fixed hp
    obtain ⟨u, o, e⟩ := southeast hs hr h (by simp [half_cell, Fin.val_rev]; omega)
      (by simp [half_cell, Fin.val_rev]; omega)
    refine ⟨u, o, e ▸ h, mem_block.mpr (.inr (.inr (.inl ?_)))⟩
    rw [← e, ← mul_smul, show half * half = 1 by decide, one_smul]
  · have h := moved_mem hr hp
    obtain ⟨u, o, e⟩ := southeast hs hr h y (by simp [turn_cell, Fin.val_rev]; omega)
    refine ⟨u, o, e ▸ h, mem_block.mpr (.inr (.inr (.inr ?_)))⟩
    rw [← e, ← mul_smul, show back * turn = 1 by decide, one_smul]
  · have h : back • p ∈ s := by
      rw [show back = turn * half by decide, mul_smul]
      exact moved_mem hr (moved_mem hr.half_fixed hp)
    obtain ⟨u, o, e⟩ := southeast hs hr h (by simp [back_cell, Fin.val_rev]; omega) x
    refine ⟨u, o, e ▸ h, mem_block.mpr (.inr (.inl ?_))⟩
    rw [← e, ← mul_smul, show turn * back = 1 by decide, one_smul]
  · obtain ⟨u, o, e⟩ := southeast hs hr hp x y
    exact ⟨u, o, e ▸ hp, mem_block.mpr (.inl e)⟩

/-- The unordered pairs read from the southeast quadrant. -/
noncomputable def pairs (s : Grid m) : Finset (Tile m) := by
  classical
  exact univ.filter (fun u => ∃ o, anchor u o ∈ s)

theorem mem_pairs : u ∈ pairs s ↔ ∃ o, anchor u o ∈ s := by
  classical
  simp [pairs]

noncomputable def orientation (s : Grid m) (x : ↥(pairs s)) : Bool :=
  Classical.choose (mem_pairs.mp x.property)

theorem orientation_mem (s : Grid m) (x : ↥(pairs s)) : anchor x.val (orientation s x) ∈ s :=
  Classical.choose_spec (mem_pairs.mp x.property)

theorem pairs_separate (hs : IsSolution s) (hr : R s) : Separate (pairs s) := by
  intro u hu v hv hne
  obtain ⟨o, hp⟩ := mem_pairs.mp hu
  obtain ⟨l, hq⟩ := mem_pairs.mp hv
  apply (compatible_iff u v o l).mpr
  intro q h ha
  have e := unique hs hp (block_subset hr hq h) ha
  subst q
  exact hne (anchor_unique h).1

theorem recover (hs : IsSolution s) (hr : R s) : assemble (pairs s) (orientation s) = s := by
  ext p
  rw [mem_assemble]
  constructor
  · rintro (rfl | ⟨u, h⟩)
    · exact center_mem hs hr
    · exact block_subset hr (orientation_mem s u) h
  · intro hp
    by_cases hc : p = center m
    · exact Or.inl hc
    obtain ⟨u, o, ha, hp'⟩ := covered hs hr hp hc
    let x : ↥(pairs s) := ⟨u, mem_pairs.mpr ⟨o, ha⟩⟩
    have ha' : anchor u (orientation s x) ∈ s := orientation_mem s x
    have e := unique hs ha ha' (.inr (.inr (.inr (by
      cases o <;> cases orientation s x <;> simp [anchor] <;> omega))))
    have eo := (anchor_unique (show anchor u o ∈ block u (orientation s x) by
      rw [e]; exact anchor_mem _ _)).2
    exact .inr ⟨x, eo ▸ hp'⟩

theorem pairs_size (hs : IsSolution s) (hr : R s) : 2 * (pairs s).card = m := by
  have h := assemble_card (pairs_separate hs hr) (orientation s)
  rw [recover hs hr, hs.1] at h
  omega

theorem pairs_assemble (t : Finset (Tile m)) (f : ↥t → Bool) :
    pairs (assemble t f) = t := by
  ext u
  simp only [mem_pairs, anchor_assemble]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

end Queens
