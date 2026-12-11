module
public import Queens.Recover

@[expose] public section
open CountCatcher.Queens Finset
open scoped Pointwise
namespace Queens
variable {m : ℕ}

/-- Admissible partitions of {1,..., m} with an optional restriction on color.
There are m endpoints and they are distinct (see `covers_endpoints`). -/
abbrev Pairing (m : ℕ) (c : ℕ → Prop) :=
  {t : Finset (Tile m) // Separate t ∧ 2 * t.card = m ∧ c (whiteCount t)}

theorem covers_endpoints {c : ℕ → Prop} (t : Pairing m c) :
    t.val.biUnion (fun u => {lo u, hi u}) = Icc 1 m := by
  have hd : (↑t.val : Set (Tile m)).PairwiseDisjoint (fun u => ({lo u, hi u} : Finset ℕ)) := by
    intro u hu v hv hne
    have h := t.property.1 _ hu _ hv hne
    simp only [Compatible] at h
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton]
    tauto
  apply eq_of_subset_of_card_le
  · intro i h
    obtain ⟨u, _, e⟩ := mem_biUnion.mp h
    have := bounds u
    simp only [mem_insert, mem_singleton] at e
    rw [mem_Icc]
    omega
  · have sz (u : Tile m) : ({lo u, hi u} : Finset ℕ).card = 2 := by
      simp [(bounds u).2.1.ne]
    rw [card_biUnion hd]
    simp [sz, Nat.mul_comm, t.property.2.1]

abbrev Oriented (m : ℕ) (c : ℕ → Prop) := Σ t : Pairing m c, ↥t.val → Bool

variable {c : ℕ → Prop}

noncomputable def place (x : Oriented m c) :
    {s : Grid m // Good c s ∧ R s} :=
  ⟨assemble x.1.val x.2,
    ⟨assemble_safe x.1.property.1 x.1.property.2.1 x.2, by
      rw [assemble_white x.1.property.1]; exact x.1.property.2.2⟩, assemble_R _⟩

theorem place_inj : Function.Injective (place (m := m) (c := c)) := by
  rintro ⟨t, f⟩ ⟨u, g⟩ he
  have h : assemble t.val f = assemble u.val g := congrArg Subtype.val he
  have e : t = u := Subtype.ext <| by
    rw [← pairs_assemble t.val f, h, pairs_assemble]
  subst u
  have fg : f = g := by
    funext x
    have hx : anchor x.val (f x) ∈ assemble t.val g := by
      rw [← h]; exact anchor_assemble.mpr ⟨x.property, rfl⟩
    obtain ⟨_, hfx⟩ := anchor_assemble.mp hx
    exact hfx.symm
  rw [fg]

theorem place_surj : Function.Surjective (place (m := m) (c := c)) := by
  rintro ⟨s, ⟨hs, hc⟩, hr⟩
  have sep := pairs_separate hs hr
  have col : c (whiteCount (pairs s)) := by
    rw [← assemble_white sep (orientation s), recover hs hr]
    exact hc
  exact ⟨⟨⟨pairs s, sep, pairs_size hs hr, col⟩, orientation s⟩, Subtype.ext (recover hs hr)⟩

noncomputable def pairingEquiv (m : ℕ) (c : ℕ → Prop) :
    Oriented m c ≃ {s : Grid m // Good c s ∧ R s} :=
  Equiv.ofBijective place ⟨place_inj, place_surj⟩

/-- The manuscript's P(k), without the choice of orientations. -/
noncomputable def P (k : ℕ) := Nat.card (Pairing (2 * k) (fun _ => True))

theorem quarter_formula (k : ℕ) (c : ℕ → Prop) :
    quarters (4 * k + 1) c = 2^k * Nat.card (Pairing (2 * k) c) := by
  classical
  let _ := Fintype.ofFinite (Pairing (2 * k) c)
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, quarters, count, ← Nat.card_congr (pairingEquiv _ c),
    Nat.card_sigma]
  have sz (t : Pairing (2 * k) c) : Nat.card (↥t.val → Bool) = 2^k := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      Fintype.card_bool]
    have := t.property.2.1
    rw [show t.val.card = k by omega]
  simp only [sz, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

theorem R_eq (k : ℕ) : quarters (4 * k + 1) (fun _ => True) = 2^k * P k :=
  quarter_formula k _

theorem R_three (k : ℕ) (c : ℕ → Prop) : quarters (4 * k + 3) c = 0 := by
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by omega, quarters, count]
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun s => by have := pairs_size (m := 2 * k + 1) s.property.1.1 s.property.2; omega⟩

/-- All choices of two disjoint pairs from 1,..., 4 have a repeated diagonal. -/
theorem pair_four (c : ℕ → Prop) : Nat.card (Pairing 4 c) = 0 := by
  have conflict : ∀ u v : Tile 4, ¬ Compatible u v := by decide +kernel
  apply Nat.card_eq_zero.mpr
  left
  constructor
  intro t
  have := t.property.2.1
  obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp (show 1 < t.val.card by omega)
  exact conflict u v (t.property.1 u hu v hv hne)

theorem P_two : P 2 = 0 := pair_four _

theorem eight_dvd_quarters {n : ℕ} (ho : Odd n) (hn : 7 ≤ n) (c : ℕ → Prop) :
    8 ∣ quarters n c := by
  obtain ⟨m, hm⟩ := ho
  let k := n / 4
  have hk : n = 4 * k + 1 ∨ n = 4 * k + 3 := by dsimp [k]; omega
  rcases hk with h | h
  · rw [h, quarter_formula]
    by_cases e : k = 2
    · rw [e, show 2 * 2 = 4 from rfl, pair_four, mul_zero]; exact dvd_zero _
    · exact dvd_mul_of_dvd_left (show 2^3 ∣ 2^k from pow_dvd_pow 2 (by omega)) _
  · rw [h, R_three]; exact dvd_zero _

end Queens
