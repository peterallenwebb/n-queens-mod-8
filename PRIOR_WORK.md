# Lean sources for the odd n-queens divisibility proof

Source survey, 11 December 2026. The lemma labels refer to `pnqueens/divisible-by-eight.tex`. This is the original pre-implementation survey. The proposed proofs are now complete. See [README.md](README.md) for the checked declarations and build instructions.

## Two sources to build on

**Use [Google DeepMind Formal Conjectures, Green 97](https://github.com/google-deepmind/formal-conjectures/blob/323cdb6a8974a4a44973400c4a503126abad1156/FormalConjectures/GreensOpenProblems/97.lean#L42-L65) for the public statement.** `Green97.numQueens n` counts permutations of `Fin n` whose column-minus-row and column-plus-row maps are injective over the integers. This counts every board once, including all distinct rotations and reflections. Negating the first map gives the manuscript's row-minus-column convention without changing injectivity. The file [checks Q(3) and Q(4) with `decide +kernel`](https://github.com/google-deepmind/formal-conjectures/blob/323cdb6a8974a4a44973400c4a503126abad1156/FormalConjectures/GreensOpenProblems/97.lean#L94-L124). The later asymptotic statements contain `sorry` and play no role here.

**Use [Fichte and Szeider's Count-Catcher](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/CountCatcherMath/Families/QueensSym.lean#L26-L125) for the proof.** In `CountCatcher.Queens`, `Solution n` consists of finite sets of n squares in `Fin n × Fin n` satisfying the manuscript's four non-attack conditions. The file already constructs the `DihedralGroup 4` action on squares and solutions, with `attack_smul` and `isSolution_smul` for arbitrary n. Its [`symOf` table](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/CountCatcherMath/Families/QueensSym.lean#L47-L59) fixes the conventions.

| Manuscript | Count-Catcher element |
| --- | --- |
| Quarter turn q, half turn h, inverse quarter turn | `r 1`, `r 2`, `r 3` |
| Column reversal κ, transpose τ, row reversal ρ, anti-diagonal reflection τ′ | `sr 0`, `sr 1`, `sr 2`, `sr 3` |

Their [`card_orbits_mul_eight`](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/CountCatcherMath/Families/QueensSym.lean#L250-L273) expresses Burnside's sum using counts of Boolean models. The [8 × 8 example](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/test/QueensSym8.lean) obtains 92 solutions, 4 half-turn fixed solutions, and 12 orbits. Its [axiom report](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/test/expected/QueensSym8.out) includes native evaluation. The general board action is separate from these numerical certificates. Burnside's identity alone still leaves the fixed-point analysis to prove.

## First milestone

Prove the following equality for **all** n, then state the main theorem using the existing count.

```lean
theorem card_solution_eq_numQueens (n : ℕ) :
    Nat.card (CountCatcher.Queens.Solution n) = Green97.numQueens n

theorem eight_dvd_numQueens {n : ℕ} (ho : Odd n) (hn : 7 ≤ n) :
    8 ∣ Green97.numQueens n
```

Count-Catcher's [`solEquivSafe`](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/CountCatcherMath/Families/QueensSym.lean#L218-L235) already passes from a set to a [safe row function](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/CountCatcherMath/Families/Queens.lean#L40-L44) via its Boolean encoding. A safe function is injective and hence a permutation of `Fin n`. Its two cross-sum inequalities translate to the two injectivity conditions in `Green97.IsQueens`. Alternatively, for a small standalone proof, take the graph of a permutation and construct the inverse using the row and column projections. Both projections are injective between n-element types, so [`Fintype.bijective_iff_injective_and_card`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Data/Fintype/EquivFin.lean#L268) applies. Finish with [`Nat.card_congr`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/SetTheory/Cardinal/Finite.lean#L93) and [`Fintype.card_subtype`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Data/Fintype/Card.lean#L394).

## What remains for the manuscript

| Step | Available machinery and proof still needed |
| --- | --- |
| `lem:color`, `lem:refl` | Use the board action and [`Fin.rev`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Data/Fin/Rev.lean#L15-L41). Prove odd-board color preservation, diagonal parity, and reflection exclusion for **any** non-attacking set of size at least two. The last generality matters when applying it to one color. |
| `lem:QH` | Define H and R by [`MulAction.fixedBy`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/GroupTheory/GroupAction/FixedPoints.lean#L67-L118) for `r 2` and `r 1`. Outside the half-turn fixed set the dihedral action is free, since a quarter turn squares to the half turn and reflections have been excluded. |
| `lem:two` | Prove the parity and forced-square arguments. For the diagonal saturation arguments, index even sums by sum divided by two and odd sums by the same quotient in a type of size n − 1. Reversing one coordinate turns the odd differences into odd sums. Use injectivity and equal cardinalities as above. |
| `lem:phi`, `lem:HR` | Construct the black-only reflection on half-turn fixed boards. Prove closure, commutation and the fixed-point exclusions. The resulting group of three commuting involutions acts freely on the half-turn fixed boards outside the quarter-turn fixed set. |
| `lem:R`, `cor:R` | Prove the center and four-square orbit description, the pairing correspondence, disjoint diagonal conditions, and the three-case obstruction at n = 9. [`Nat.card_fun`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/SetTheory/Cardinal/Finite.lean#L246) counts the independent Boolean orientations once the correspondence is established. |
| `thm:color` | Carry the white count through the actions and pairing correspondence. Prove divisibility in each fiber, then recover the total by [summing the fiber cardinalities](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1017-L1023). |

**One counting argument works twice.** Mathlib's [`MulAction.selfEquivOrbitsQuotientProd`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/GroupTheory/GroupAction/Quotient.lean#L388-L407) gives an equivalence of a free action's underlying type with the orbit quotient times the group. Apply `Nat.card_congr` and `Nat.card_prod` to obtain group-order divisibility. The two free actions above give 8 dividing Q − H and H − R directly. For the additional assertion 4 divides R, restrict to the subgroup generated by ρ and φ on the quarter-turn fixed boards. The manuscript's same exclusions give freeness there.

## Integration and attribution

The inspected [Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/blob/323cdb6a8974a4a44973400c4a503126abad1156/lakefile.toml) uses Lean/Mathlib 4.33.1, [Count-Catcher](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/lakefile.toml) uses 4.30.0, and the locally installed toolchain is 4.36.0. I recommend a small attributed port of the definitions and board action to 4.36.0, with a source comparison against the pinned lines above. An alternative for a literal upstream theorem statement is to pin Formal Conjectures and port only the board action to its version. Both projects use Apache-2.0. Preserve license and attribution material, including [Count-Catcher's NOTICE](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/NOTICE), and mark changes. Check `#print axioms` on the bridge and final theorems for any dependency beyond `propext`, `Classical.choice`, and `Quot.sound`.

## Other precedents and search limits

- [Open Math Agents, A000170](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a000170.lean) defines the count via absolute differences on permutations. [Jouko Kines, `SecondLean.Spec.isSolution_iff`](https://github.com/jookis/toroidal-queens-lean/blob/d43d08f98ab694e1dfa1722b867aff90789c44d5/SecondLean/Spec.lean#L29-L73) proves the ordinary-board absolute-difference and injectivity tests equivalent, despite the project's toroidal focus.
- [Dilan Steven Mejia, `ArticuloA.count`](https://github.com/Dilanst/n-queens-last-layers/blob/d4de3fbc87910bc13d5e119080f5874dc38f67bd/en/lean_completability_final_layers/sources/Interpretacion.lean#L54-L107) counts legal placements with a specified number of queens using board masks. [LeanCSP's model equivalence](https://github.com/leansolving/leancsp/blob/e6bd621cce274e7380935ea40693805e03e200c5/CSP/L2S/Proofs/NQueensEquivalence.lean#L1741-L1765) and [horizontal reflection](https://github.com/leansolving/leancsp/blob/e6bd621cce274e7380935ea40693805e03e200c5/CSP/L2S/Proofs/NQueensSB.lean#L180) cover related facts in a constraint encoding. [Why3](https://toccata.gitlabpages.inria.fr/toccata/gallery/queens_bv.en.html) has a verified enumeration precedent outside Lean.
- [Hugo Nielsen, Lemma 2 and Theorem 4](https://arxiv.org/pdf/2601.05856#page=3) give the full-solution reflection exclusion and orbit decomposition on paper. The manuscript does not require the mod-4 theorem.
- I searched public GitHub repositories, indexed papers and project pages, and inspected Mathlib 4.36.0, Formal Conjectures and SequenceLib sources. I found no general Lean proof of the three congruences, the color-class bounds, the black-only involution, the quarter-turn pairing formula or the final divisibility theorems. Unindexed or unpublished work could still exist.
