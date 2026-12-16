module
public import Queens.Orbits

/-!
# Divisibility by four

We adapt Hugo Nielsen's border argument (arXiv:2601.05856, §3). On a
quarter-turn invariant solution, we can reflect the border and interior
independently. Keeping the center in the interior works for both parities.
-/

@[expose] public section
open CountCatcher.Queens Finset DihedralGroup
open scoped Pointwise
namespace Queens
variable {n : ℕ} {s : Board n} {p q : Cell n}

theorem R.stable (h : R s) (g : D) : R (g • s) := by
  have conj : ∀ d : D, turn * d = d * turn ∨ turn * d = d * turn⁻¹ := by decide
  unfold R at *
  rw [← mul_smul]
  rcases conj g with e | e
  · rw [e, mul_smul, h]
  · rw [e, mul_smul, inv_smul_eq_iff.mpr h.symm]

namespace Four

abbrev K := Multiplicative (ZMod 2 × ZMod 2)

theorem order : Nat.card K = 4 := by rw [Nat.card_eq_fintype_card]; decide

/-- Representatives of the board symmetries modulo the half turn. -/
def rep (g : K) : D := whiteSym (Multiplicative.ofAdd (g.toAdd.1, g.toAdd.2, 0))

/-- Among the half-turn fixed solutions, the ones without quarter-turn
symmetry come in fours. The two generators are row reversal and transpose. -/
theorem outside_quarters (hn : 2 ≤ n) :
    4 ∣ count (fun s : Board n => (Good (fun _ => True) s ∧ H s) ∧ ¬ R s) := by
  have prod : ∀ g j, rep g * rep j = rep (g * j) ∨
      rep g * rep j = rep (g * j) * half := by decide
  have casesK : ∀ g, g = 1 ∨ rep g = turn ∨ ∃ i, rep g = sr i := by decide
  rw [← order]
  apply free_count _ (fun g s => rep g • s)
  · intro g s h
    exact ⟨⟨⟨isSolution_smul _ h.1.1.1, trivial⟩, h.1.2.stable _⟩,
      fun e => h.2 (by simpa using e.stable (rep g)⁻¹)⟩
  · exact fun _ _ => one_smul D _
  · intro g j s h
    rw [← mul_smul]
    rcases prod g j with e | e
    · rw [e]
    · rw [e, mul_smul, show half • s = s from h.1.2]
  · intro g s h e
    rcases casesK g with hg | hg | ⟨i, hg⟩
    · exact hg
    · rw [hg] at e; exact (h.2 e).elim
    · rw [hg] at e
      have hs := h.1.1.1
      exact (no_reflection_subset hs (Subset.refl s) (by rw [hs.1]; exact hn) i e).elim

def Border (p : Cell n) : Prop :=
  p.1.val = 0 ∨ p.1.val = n - 1 ∨ p.2.val = 0 ∨ p.2.val = n - 1

instance (p : Cell n) : Decidable (Border p) := by unfold Border; infer_instance

def rim (s : Board n) := s.filter Border
def inside (s : Board n) := s.filter (fun p => ¬ Border p)

/-- The first and last rows contribute two distinct border queens.
The four sides contain at most four queens altogether. -/
theorem sizes (hs : IsSolution s) (hn : 6 ≤ n) : 2 ≤ (rim s).card ∧ 2 ≤ (inside s).card := by
  constructor
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨n - 1, by omega⟩
    refine one_lt_card.mpr ⟨(i, perm hs i), mem_filter.mpr ⟨perm_mem hs i, .inl rfl⟩,
      (j, perm hs j), mem_filter.mpr ⟨perm_mem hs j, .inr (.inl rfl)⟩, ?_⟩
    intro e
    have h : i.val = j.val := congrArg (fun p => p.1.val) e
    dsimp [i, j] at h
    omega
  · have row (i : ℕ) : (s.filter (fun p => p.1.val = i)).card ≤ 1 := by
      apply card_le_one.mpr
      simp only [mem_filter]
      rintro p ⟨hp, ep⟩ q ⟨hq, eq⟩
      exact unique hs hp hq (.inl (Fin.ext (ep.trans eq.symm)))
    have col (i : ℕ) : (s.filter (fun p => p.2.val = i)).card ≤ 1 := by
      apply card_le_one.mpr
      simp only [mem_filter]
      rintro p ⟨hp, ep⟩ q ⟨hq, eq⟩
      exact unique hs hp hq (.inr (.inl (Fin.ext (ep.trans eq.symm))))
    have bound : (rim s).card ≤ 4 := by
      change (s.filter (fun p => p.1.val = 0 ∨ p.1.val = n - 1 ∨
        p.2.val = 0 ∨ p.2.val = n - 1)).card ≤ 4
      simp only [filter_or]
      exact (card_union_le _ _).trans (Nat.add_le_add (row 0)
        ((card_union_le _ _).trans (Nat.add_le_add (row (n - 1))
          ((card_union_le _ _).trans (Nat.add_le_add (col 0) (col (n - 1)))))))
    have sz : (rim s).card + (inside s).card = n :=
      (card_filter_add_card_filter_not Border).trans hs.1
    omega

theorem border_smul (g : D) (p : Cell n) : Border (g • p) ↔ Border p := by
  rw [smul_def]
  obtain ⟨a, b, c⟩ := symOf g
  cases a <;> cases b <;> cases c <;>
    simp only [Border, BoardSym.apply, Fin.val_rev, ite_true, ite_false, Bool.false_eq_true] <;>
    omega

theorem parts_smul (g : D) (s : Board n) :
    rim (g • s) = g • rim s ∧ inside (g • s) = g • inside s := by
  constructor <;> ext p <;>
    rw [← smul_inv_smul g p] <;>
    simp only [rim, inside, mem_filter, smul_mem_smul_finset_iff, border_smul]

theorem parts_R (h : R s) : R (rim s) ∧ R (inside s) := by
  unfold R at *
  have e := parts_smul turn s
  rw [h] at e
  exact ⟨e.1.symm, e.2.symm⟩

/-- Each line through the reflected square already passes through a
rotation of the original square. This includes both kinds of diagonal. -/
theorem reflect_attack (hp : p ∈ s) (hr : R s) (ha : Attack (flipRow • p) q) :
    ∃ x ∈ s, Attack x q := by
  change Attack (p.1.rev, p.2) q at ha
  rcases ha with e | e | e | e
  · exact ⟨half • p, moved_mem hr.half_fixed hp, .inl e⟩
  · exact ⟨p, hp, .inr (.inl e)⟩
  · refine ⟨turn • (half • p), moved_mem hr (moved_mem hr.half_fixed hp), ?_⟩
    change Attack (p.2.rev, p.1.rev.rev) q
    right; right; left
    simp only [Fin.rev_rev, Fin.val_rev] at e ⊢
    omega
  · exact ⟨turn • p, moved_mem hr hp, .inr (.inr (.inr ((Nat.add_comm _ _).trans e)))⟩

def mirror (i : ZMod 2) : D := if i = 0 then 1 else flipRow

theorem mirror_mul : ∀ i j, mirror (i + j) = mirror i * mirror j := by decide

def act (g : K) (s : Board n) : Board n :=
  mirror g.toAdd.1 • rim s ∪ mirror g.toAdd.2 • inside s

theorem parts_act (g : K) (s : Board n) :
    rim (act g s) = mirror g.toAdd.1 • rim s ∧
    inside (act g s) = mirror g.toAdd.2 • inside s := by
  unfold act
  rw [← (parts_smul _ _).1, ← (parts_smul _ _).2]
  constructor <;> ext x <;> simp only [rim, inside, mem_union, mem_filter] <;> tauto

theorem act_mul (g j : K) (s : Board n) : act (g * j) s = act g (act j s) := by
  change mirror (g.toAdd.1 + j.toAdd.1) • rim s ∪
    mirror (g.toAdd.2 + j.toAdd.2) • inside s =
    mirror g.toAdd.1 • rim (act j s) ∪ mirror g.toAdd.2 • inside (act j s)
  rw [(parts_act j s).1, (parts_act j s).2, mirror_mul, mirror_mul, mul_smul, mul_smul]

theorem act_R (g : K) (hr : R s) : R (act g s) := by
  have ha := (parts_R hr).1.stable (mirror g.toAdd.1)
  have hb := (parts_R hr).2.stable (mirror g.toAdd.2)
  unfold R act
  rw [smul_finset_union, ha, hb]

theorem mixed (hs : IsSolution s) (hr : R s) (hp : p ∈ rim s) (hq : q ∈ inside s)
    (i j : ZMod 2) : ¬ Attack (mirror i • p) (mirror j • q) := by
  intro ha
  have h := (attack_smul (mirror j)⁻¹ _ _).mpr ha
  rw [inv_smul_smul, ← mul_smul] at h
  have clear : ∀ x ∈ rim s, ¬ Attack x q := by
    intro x hx e
    have eq := unique hs (mem_filter.mp hx).1 (mem_filter.mp hq).1 e
    exact (mem_filter.mp hq).2 (eq ▸ (mem_filter.mp hx).2)
  have casesM : ∀ a b, (mirror b)⁻¹ * mirror a = 1 ∨
      (mirror b)⁻¹ * mirror a = flipRow := by decide
  rcases casesM i j with e | e
  · rw [e, one_smul] at h
    exact clear p hp h
  · rw [e] at h
    obtain ⟨x, hx, he⟩ := reflect_attack hp (parts_R hr).1 h
    exact clear x hx he

theorem act_solution (g : K) (hs : IsSolution s) (hr : R s) : IsSolution (act g s) := by
  have sz (t : Board n) : (rim t).card + (inside t).card = t.card :=
    card_filter_add_card_filter_not _
  constructor
  · rw [← sz, (parts_act g s).1, (parts_act g s).2, card_smul_finset,
      card_smul_finset, sz, hs.1]
  simp only [act, mem_union, mem_smul_finset]
  intro p hp q hq hne ha
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases hq with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact hne (congrArg (fun z => mirror g.toAdd.1 • z)
      (unique hs (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((attack_smul _ _ _).mp ha)))
  · exact mixed hs hr hx hy _ _ ha
  · apply mixed hs hr hy hx g.toAdd.1 g.toAdd.2
    unfold Attack at *
    omega
  · exact hne (congrArg (fun z => mirror g.toAdd.2 • z)
      (unique hs (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((attack_smul _ _ _).mp ha)))

theorem act_free (hn : 6 ≤ n) (hs : IsSolution s) (g : K) (e : act g s = s) : g = 1 := by
  have fixed {t : Board n} (sub : t ⊆ s) (sz : 2 ≤ t.card) {i : ZMod 2}
      (eq : mirror i • t = t) : i = 0 := by
    by_contra h
    rw [mirror, ite_eq_right h] at eq
    exact no_reflection_subset hs sub sz 2 eq
  have h₁ := fixed (filter_subset Border s) (sizes hs hn).1
    ((parts_act g s).1.symm.trans (congrArg rim e))
  have h₂ := fixed (filter_subset (fun x => ¬ Border x) s) (sizes hs hn).2
    ((parts_act g s).2.symm.trans (congrArg inside e))
  exact Multiplicative.toAdd.injective (Prod.ext h₁ h₂)

/-- Nielsen's second factor of two comes from the interior, after the
first factor of two from the orientation of the border. -/
theorem four_dvd_quarters_all (hn : 6 ≤ n) :
    4 ∣ quarters n (fun _ => True) := by
  rw [← order]
  apply free_count _ act
  · exact fun g _ h => ⟨⟨act_solution g h.1.1 h.2, trivial⟩, act_R g h.2⟩
  · intro t _
    change (1 : D) • rim t ∪ (1 : D) • inside t = t
    rw [one_smul, one_smul]
    exact filter_union_filter_not_eq _ _
  · exact fun g j t _ => act_mul g j t
  · exact fun g _ h => act_free hn h.1.1 g

theorem four_dvd_halves (hn : 6 ≤ n) : 4 ∣ halves n (fun _ => True) := by
  rw [halves_split]
  exact dvd_add (four_dvd_quarters_all hn) (outside_quarters (by omega))

end Four

/-- Hugo Nielsen, *The n-queens solution count Q(n) is divisible by 4*,
Theorem 1 (arXiv:2601.05856), for every board size at least six. -/
theorem four_dvd_numQueens (hn : 6 ≤ n) : 4 ∣ Green97.numQueens n :=
  ((QH_all (n := n) (by omega)).dvd_iff (by decide : 4 ∣ 8)).mpr (Four.four_dvd_halves hn)

end Queens
