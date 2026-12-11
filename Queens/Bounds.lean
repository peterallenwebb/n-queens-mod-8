module
public import Queens.Colors

@[expose] public section
open CountCatcher.Queens Finset DihedralGroup
open scoped Pointwise
namespace Queens
variable {n : ℕ} {s : Board n} {p q : Cell n}

/-- Summing row and column indices gives twice the sum of all indices.
Reducing this identity modulo two counts the queens on black squares. -/
theorem black_even (hs : IsSolution s) : Even (B s).card := by
  have hr : ∑ p ∈ s, p.1.val = ∑ i : Fin n, i.val := by
    rw [← sum_attach]; exact (rows hs).sum_comp Fin.val
  have hc : ∑ p ∈ s, p.2.val = ∑ i : Fin n, i.val := by
    rw [← sum_attach]; exact (cols hs).sum_comp Fin.val
  have e : (B s).card + 2 * ∑ p ∈ s, (p.1.val + p.2.val) / 2 =
      ∑ p ∈ s, (p.1.val + p.2.val) := by
    rw [B, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold White
    split <;> omega
  rw [sum_add_distrib, hr, hc] at e
  exact ⟨(∑ i : Fin n, i.val) - ∑ p ∈ s, (p.1.val + p.2.val) / 2, by omega⟩

/-- Saturation of a family of diagonals indexed by consecutive integers. -/
theorem saturated {t : Board n} (hs : IsSolution s) (sub : t ⊆ s)
    (f : Cell n → ℕ) (inj : ∀ p q, f p = f q → Attack p q)
    (a : ℕ) (ha : ∀ p ∈ t, ∃ i < t.card, f p = 2 * i + a) :
    ∀ i < t.card, ∃ p ∈ s, f p = 2 * i + a := by
  have he : t.image f = (range t.card).image (fun i => 2 * i + a) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      obtain ⟨i, hi, e⟩ := ha p hp
      exact mem_image.mpr ⟨i, mem_range.mpr hi, e.symm⟩
    · rw [card_image_of_injOn (f := f) (s := t) (fun p hp q hq e =>
        unique hs (sub hp) (sub hq) (inj p q e))]
      exact card_image_le.trans (le_of_eq (card_range _))
  intro i hi
  obtain ⟨p, hp, e⟩ := mem_image.mp (he.symm ▸
    (show 2 * i + a ∈ (range t.card).image (fun j => 2 * j + a) from
      mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩) : 2 * i + a ∈ t.image f)
  exact ⟨p, sub hp, e⟩

theorem two_black (hn : 2 ≤ n) (hs : IsSolution s) : 2 ≤ (B s).card := by
  by_contra! h
  obtain ⟨k, hk⟩ := black_even hs
  have empty := card_eq_zero.mp (show (B s).card = 0 by omega)
  have hw : ∀ p ∈ s, White p := by
    intro p hp
    by_contra hc
    have := mem_B.mpr ⟨hp, hc⟩
    simp [empty] at this
  have sz := hs.1
  have full := saturated hs (Subset.refl s) (fun p => p.1.val + p.2.val)
    (fun _ _ e => .inr (.inr (.inr e))) 0 (by
      intro p hp
      have hc := hw p hp
      unfold White at hc
      exact ⟨(p.1.val + p.2.val) / 2, by omega, by omega⟩)
  obtain ⟨p, hp, ep⟩ := full 0 (by omega)
  obtain ⟨q, hq, eq⟩ := full (n - 1) (by omega)
  dsimp at ep eq
  have := unique hs hp hq (.inr (.inr (.inl (by omega))))
  subst q; omega

private theorem separate (hs : IsSolution s) (hp : p ∈ s) (hq : q ∈ s) :
    (p.1.val = q.1.val ↔ p.2.val = q.2.val) := by
  constructor
  · intro e; rw [unique hs hp hq (.inl (Fin.ext e))]
  · intro e; rw [unique hs hp hq (.inr (.inl (Fin.ext e)))]

private theorem odd_sums (hs : IsSolution s) (hw : (W s).card = 1) :
    ∀ i < (B s).card, ∃ p ∈ s, p.1.val + p.2.val = 2 * i + 1 := by
  have sz := hs.1
  have hsize := split_size s
  apply saturated hs (show B s ⊆ s from filter_subset _ _) (fun p => p.1.val + p.2.val)
    (fun _ _ e => .inr (.inr (.inr e))) 1
  intro x hx
  have nc := (mem_B.mp hx).2
  unfold White at nc
  exact ⟨(x.1.val + x.2.val) / 2, by omega, by omega⟩

/-- Starting with (0, 1), force three other queens around the perimeter.
They leave no legal square with row plus column equal to three. -/
private theorem corner (ho : Odd n) (hn : 7 ≤ n) (hs : IsSolution s)
    (hw : (W s).card = 1) (hp : p ∈ s) (ep : p.1.val = 0) (fp : p.2.val = 1) :
    False := by
  have sz := hs.1
  have hsize := split_size s
  have hb : (B s).card = n - 1 := by omega
  have sub : B s ⊆ s := filter_subset _ _
  have sums := odd_sums hs hw
  obtain ⟨k, hk⟩ := ho
  have diffs := saturated hs sub (fun p => n - 1 - p.1.val + p.2.val)
    (fun x y e => .inr (.inr (.inl (by omega)))) 1 (by
      intro x hx
      have nc := (mem_B.mp hx).2
      unfold White at nc
      exact ⟨(n - 1 - x.1.val + x.2.val) / 2, by omega, by omega⟩)
  obtain ⟨a, ha, ea⟩ := diffs (n - 2) (by omega)
  obtain ⟨b, hb', eb⟩ := sums (n - 2) (by omega)
  obtain ⟨c, hc, ec⟩ := diffs 0 (by omega)
  obtain ⟨d, hd, ed⟩ := sums 1 (by omega)
  dsimp at ea eb ec ed
  have pa := separate hs hp ha
  have pos_a : a.1.val = 1 ∧ a.2.val = n - 1 := by omega
  have ab := separate hs ha hb'
  have pos_b : b.1.val = n - 1 ∧ b.2.val = n - 2 := by omega
  have bc := separate hs hb' hc
  have pos_c : c.1.val = n - 2 ∧ c.2.val = 0 := by omega
  clear pa ab bc
  have pd := separate hs hp hd
  have ad := separate hs ha hd
  have cd := separate hs hc hd
  omega

theorem three_white (ho : Odd n) (hn : 7 ≤ n) (hs : IsSolution s) : 3 ≤ (W s).card := by
  by_contra! h
  have sz := hs.1
  have hsize := split_size s
  obtain ⟨k, hk⟩ := black_even hs
  have oddn := ho
  obtain ⟨m, hm⟩ := oddn
  have hw : (W s).card = 1 := by omega
  obtain ⟨p, hp, ep⟩ := odd_sums hs hw 0 (by omega)
  dsimp at ep
  by_cases h0 : p.1.val = 0
  · exact corner ho hn hs hw hp h0 (by omega)
  · apply corner ho hn (isSolution_smul tr hs) _ (p := tr • p)
    · exact mem_smul_finset.mpr ⟨p, hp, rfl⟩
    · change p.2.val = 0; omega
    · change p.1.val = 1; omega
    · rw [W_smul ho, card_smul_finset, hw]

end Queens
