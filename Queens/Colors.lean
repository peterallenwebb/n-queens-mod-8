module
public import Queens.Bridge

@[expose] public section
open CountCatcher.Queens Finset DihedralGroup
open scoped Pointwise
namespace Queens
variable {n : ℕ} {s : Board n} {p q : Cell n}

abbrev D := DihedralGroup 4
abbrev turn : D := r 1
abbrev half : D := r 2
abbrev flipRow : D := sr 2
abbrev tr : D := sr 1

def White (p : Cell n) : Prop := (p.1.val + p.2.val) % 2 = 0
instance (p : Cell n) : Decidable (White p) := by unfold White; infer_instance

def W (s : Board n) := s.filter White
def B (s : Board n) := s.filter (fun p => ¬ White p)

@[simp] theorem mem_W : p ∈ W s ↔ p ∈ s ∧ White p := mem_filter
@[simp] theorem mem_B : p ∈ B s ↔ p ∈ s ∧ ¬ White p := mem_filter

theorem split_board (s : Board n) : W s ∪ B s = s := filter_union_filter_not_eq _ _
theorem split_size (s : Board n) : (W s).card + (B s).card = s.card :=
  card_filter_add_card_filter_not _

theorem white_smul (ho : Odd n) (g : D) (p : Cell n) : White (g • p) ↔ White p := by
  rw [smul_def]
  obtain ⟨k, hk⟩ := ho
  obtain ⟨a, b, c⟩ := symOf g
  cases a <;> cases b <;> cases c <;>
    simp only [White, BoardSym.apply, Fin.val_rev, ite_true, ite_false, Bool.false_eq_true] <;>
    omega

theorem white_diag (hp : White p) (hq : ¬ White q) (h : Attack p q) :
    p.1 = q.1 ∨ p.2 = q.2 := by
  unfold Attack at h
  unfold White at *
  omega

theorem W_smul (ho : Odd n) (g : D) (s : Board n) : W (g • s) = g • W s := by
  ext x
  simp only [mem_W, mem_smul_finset]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hc⟩
    exact ⟨p, ⟨hp, (white_smul ho g p).mp hc⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, (white_smul ho g p).mpr hc⟩

theorem B_smul (ho : Odd n) (g : D) (s : Board n) : B (g • s) = g • B s := by
  ext x
  simp only [mem_B, mem_smul_finset]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hc⟩
    exact ⟨p, ⟨hp, mt (white_smul ho g p).mpr hc⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, mt (white_smul ho g p).mp hc⟩

theorem moved_mem {g : D} (e : g • s = s) (hp : p ∈ s) : g • p ∈ s :=
  e ▸ (show g • p ∈ g • s from mem_smul_finset.mpr ⟨p, hp, rfl⟩)

theorem four_cases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- Lemma refl applies even to placements which cannot be extended to solutions. -/
theorem no_reflection {t : Board n}
    (safe : ∀ p ∈ t, ∀ q ∈ t, Attack p q → p = q)
    (ht : 2 ≤ t.card) (i : ZMod 4) : (sr i : D) • t ≠ t := by
  intro e
  have fixed (p : Cell n) (hp : p ∈ t) : (sr i : D) • p = p := by
    apply safe _ (moved_mem e hp) _ hp
    rcases four_cases i with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inr (Nat.add_comm _ _)))
    · exact .inr (.inl rfl)
    · change Attack (p.2.rev, p.1.rev) p
      simp only [Attack, Fin.val_rev]; omega
  obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.mp ht
  apply hne
  apply safe _ hp _ hq
  have ep := congrArg Prod.fst (fixed p hp)
  have eq := congrArg Prod.fst (fixed q hq)
  rcases four_cases i with rfl | rfl | rfl | rfl
  · have a : p.2.rev = p.2 := congrArg Prod.snd (fixed p hp)
    have b : q.2.rev = q.2 := congrArg Prod.snd (fixed q hq)
    right; left; simp only [Fin.ext_iff, Fin.val_rev] at a b ⊢; omega
  · change p.2 = p.1 at ep
    change q.2 = q.1 at eq
    right; right; left; rw [ep, eq, Nat.add_comm]
  · change p.1.rev = p.1 at ep
    change q.1.rev = q.1 at eq
    left; simp only [Fin.ext_iff, Fin.val_rev] at ep eq ⊢; omega
  · change p.2.rev = p.1 at ep
    change q.2.rev = q.1 at eq
    right; right; right; simp only [Fin.ext_iff, Fin.val_rev] at ep eq; omega

theorem no_reflection_subset (hs : IsSolution s) {t : Board n} (sub : t ⊆ s)
    (ht : 2 ≤ t.card) (i : ZMod 4) : (sr i : D) • t ≠ t :=
  no_reflection (fun _ hp _ hq => unique hs (sub hp) (sub hq)) ht i

end Queens
