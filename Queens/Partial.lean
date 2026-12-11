module
public import Queens.Bounds

@[expose] public section
open CountCatcher.Queens Finset DihedralGroup
open scoped Pointwise
namespace Queens
variable {n : ℕ} {s : Board n} {p q : Cell n}

def H (s : Board n) := half • s = s
def R (s : Board n) := turn • s = s

theorem R.half_fixed (h : R s) : H s := by
  unfold R at h
  unfold H
  rw [show half = turn * turn by decide, mul_smul, h, h]

theorem H.stable (h : H s) (g : D) : H (g • s) := by
  have comm : ∀ d : D, half * d = d * half := by decide
  unfold H at *
  rw [← mul_smul, comm, mul_smul, h]

theorem H.parts (ho : Odd n) (h : H s) : H (W s) ∧ H (B s) := by
  unfold H at *
  rw [← W_smul ho, ← B_smul ho, h]
  exact ⟨rfl, rfl⟩

/-- Independent symmetries on the two colors, before imposing the row condition. -/
def paint (a b : D) (s : Board n) : Board n := a • W s ∪ b • B s

theorem painted (ho : Odd n) (a b : D) (s : Board n) :
    W (paint a b s) = a • W s ∧ B (paint a b s) = b • B s := by
  unfold paint
  rw [← W_smul ho, ← B_smul ho]
  constructor <;> ext p <;> simp only [mem_W, mem_B, mem_union] <;> tauto

theorem paint_size (ho : Odd n) (a b : D) (s : Board n) : (paint a b s).card = s.card := by
  rw [← split_size, (painted ho a b s).1, (painted ho a b s).2,
      card_smul_finset, card_smul_finset, split_size]

theorem H.paint_fixed (ho : Odd n) (h : H s) (a b : D) : H (paint a b s) := by
  unfold H paint
  rw [smul_finset_union, ((H.parts ho h).1.stable a : half • (a • W s) = _),
    ((H.parts ho h).2.stable b : half • (b • B s) = _)]

def phi (s : Board n) := paint 1 flipRow s

theorem phi_phi (ho : Odd n) (s : Board n) : phi (phi s) = s := by
  change (1 : D) • W (paint 1 flipRow s) ∪ flipRow • B (paint 1 flipRow s) = s
  rw [(painted ho _ _ _).1, (painted ho _ _ _).2, ← mul_smul flipRow,
      show flipRow * flipRow = 1 by decide, one_smul, one_smul, one_smul, split_board]

theorem phi_solution (ho : Odd n) (hs : IsSolution s) (h : H s) : IsSolution (phi s) := by
  have mixed (p q : Cell n) (hp : p ∈ W s) (hq : q ∈ B s) :
      ¬ Attack p (flipRow • q) := by
    intro ha
    obtain ⟨hp, wp⟩ := mem_W.mp hp
    obtain ⟨hq, bq⟩ := mem_B.mp hq
    have ne : p ≠ q := fun e => bq (e ▸ wp)
    rcases white_diag wp (mt (white_smul ho flipRow q).mp bq) ha with er | ec
    · have e := unique hs hp (moved_mem h hq) (.inl (show p.1 = (half • q).1 from er))
      exact bq ((white_smul ho half q).mp (e ▸ wp))
    · exact ne (unique hs hp hq (.inr (.inl ec)))
  refine ⟨(paint_size ho 1 flipRow s).trans hs.1, ?_⟩
  simp only [phi, paint, one_smul, mem_union, mem_smul_finset]
  intro p hp q hq hne ha
  rcases hp with hp | ⟨x, hx, rfl⟩ <;> rcases hq with hq | ⟨y, hy, rfl⟩
  · exact hne (unique hs (mem_W.mp hp).1 (mem_W.mp hq).1 ha)
  · exact mixed p y hp hy ha
  · apply mixed q x hq hx
    unfold Attack at *
    omega
  · exact hne (congrArg (fun z => flipRow • z)
      (unique hs (mem_B.mp hx).1 (mem_B.mp hy).1 ((attack_smul _ _ _).mp ha)))

end Queens
