# Divisibility of the n-queens count by four and eight

Let $Q(n)$ count placements of $n$ mutually non-attacking queens on an
$n \times n$ chessboard. For every $n \ge 6$, **four divides $Q(n)$**.
For odd $n \ge 7$, **eight divides $Q(n)$**.
The latter result also holds separately for each possible number of white queens,
where a square is white if its zero-based row and column sum to an even number.

Import [Queens](Queens.lean) to access all three theorems in the `Queens` namespace.

```lean
theorem four_dvd_numQueens {n : ℕ} (hn : 6 ≤ n) :
    4 ∣ Green97.numQueens n

theorem eight_dvd_numQueens {n : ℕ} (ho : Odd n) (hn : 7 ≤ n) :
    8 ∣ Green97.numQueens n

theorem eight_dvd_white {n : ℕ} (ho : Odd n) (hn : 7 ≤ n) (w : ℤ) :
    8 ∣ Nat.card {s : Solution n // ((W s.val).card : ℤ) = w}
```

## Check the proofs

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the project root.

```sh
lake exe cache get
lake --wfail build
./scripts/recheck.sh
```

The project pins Lean and Mathlib 4.36.0. The default build includes
[Audit.lean](Audit.lean), which checks boundary cases and rejects any axiom
other than `propext`, `Classical.choice`, and `Quot.sound` in the listed results.
The separate [recheck script](scripts/recheck.sh) exports the theorems and
their dependencies, then replays the same export with Lean's kernel and
Nanoda, an independent type checker with the same axiom allowlist. The
pinned Linux Lean toolchain includes all three tools.

## Proof guide

Write $H$ and $R$ for the counts of solutions invariant under the half turn
and the quarter turn respectively. Both proofs use $Q \equiv H \pmod{8}$,
proved for all $n \ge 2$ in [Orbits](Queens/Orbits.lean) (`QH_all`).

### Four divides Q(n) for all n ≥ 6

[Four](Queens/Four.lean) adapts the border argument in
[Hugo Nielsen's proof, Theorem 1 and §3](https://arxiv.org/abs/2601.05856).
The proof works for both parities and is independent of the mod-8 theorem.

Among half-turn invariant solutions, those without quarter-turn symmetry
come in groups of four under row reversal and transposition. The two
reflections commute on these boards, and their product acts as a quarter turn.
None of the three nonidentity operations can fix such a board.

For a quarter-turn invariant solution, split the queens into those on the
border and those in the interior. Reflect either part, both, or neither.
Every row, column or diagonal through a reflected queen already passes through
one of its four rotations, so the two parts still cannot attack each other.
The first and last rows supply at least two border queens. The four sides
hold at most four queens, leaving at least two inside for $n \ge 6$.
Neither part can be fixed by a reflection, so the four choices give four
distinct solutions. Thus both $R$ and $H-R$ are divisible by four, and so is $Q$.

The [audit](Audit.lean) checks $Q(5)=10$ and $Q(6)=4$ by kernel reduction.

### Eight divides Q(n) for odd n ≥ 7

This proof follows the manuscript *The number of solutions of the n-queens
problem is divisible by 8 for odd n ≥ 7*.

| Step | Where to read it |
| --- | --- |
| The same count in two representations | [Bridge](Queens/Bridge.lean) proves `card_solution_eq_numQueens` by a bijection for every board size. |
| Color preservation and reflection exclusion | [Colors](Queens/Colors.lean) proves that a reflection cannot fix any non-attacking set of two or more queens. |
| At least two black and three white queens | [Bounds](Queens/Bounds.lean) uses parity and saturation of diagonals. The private lemma `corner` forces three perimeter queens and rules out the last candidate diagonal. |
| Reflect only the black queens | [Partial](Queens/Partial.lean) proves closure and involutivity of `phi` on half-turn fixed solutions. |
| $Q \equiv H \equiv R \pmod{8}$ | [Orbits](Queens/Orbits.lean) applies Mathlib's free-action equivalence twice. The first action is dihedral. The second uses the two reflections and `phi`. |
| Four-square orbits and diagonal constraints | [Tiles](Queens/Tiles.lean) represents an unordered pair by increasing positive distances from the center. A Boolean chooses its orientation. |
| From pairs to boards and back | [Assemble](Queens/Assemble.lean) proves safety and computes the white count. [Recover](Queens/Recover.lean) recovers the pair and orientation from each orbit's uniquely determined southeast queen. |
| $R(4k+1)=2^kP(k)$ and $R(4k+3)=0$ | [Pairing](Queens/Pairing.lean) proves the bijection, counts independent orientations, and checks $P(2)=0$ by kernel reduction on pairs from $\{1,2,3,4\}$. |
| Both mod-8 theorems | [Queens](Queens.lean) specializes a single proof with an arbitrary predicate on the number of white queens. |

The color symmetry needs odd $n$, and the color bounds require $n \ge 7$.

## Sources and license

[Green97](Queens/Green97.lean) retains the ordinary permutation count from
[Google DeepMind's Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/323cdb6a8974a4a44973400c4a503126abad1156/FormalConjectures/GreensOpenProblems/97.lean#L42-L65).
[Board](Queens/Board.lean) retains the solution type and dihedral action from
[Fichte and Szeider's Count-Catcher](https://github.com/leansolving/count-catcher/blob/d2f6db13e111292fb5f9981f4d4b4184ab6bfcb8/lean/CountCatcherMath/Families/QueensSym.lean#L26-L125).
These are attributed source excerpts adapted to a single toolchain. They
exclude the unrelated open conjectures and the SAT checker.

See [NOTICE](NOTICE), the [Apache 2.0 license](LICENSE), and the
[prior-work survey](PRIOR_WORK.md).
