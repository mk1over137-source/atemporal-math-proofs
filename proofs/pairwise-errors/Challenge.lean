-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import Mathlib

/-!
# The sharp constant for reducing quantum state discrimination to pairs

A quantum system is in one of `N` known states. The state `i` has density matrix `ρ i` and occurs
with probability `w i`. We write `A i = w i • ρ i`. These are positive semidefinite matrices, the
*weighted states*, and their traces add up to one. A measurement with `N` outcomes guesses the
state. Let `optError A` be its least probability of error and let `pairSum A` be the sum, over all
pairs `i < j`, of the least error `pairError (A i) (A j)` of a test between the two weighted states
of the pair.

Audenaert and Mosonyi conjectured in 2014 that `optError A ≤ c * pairSum A` with a constant that
depends only on `N` (arXiv:1401.7658, Conjecture 2.3). Cheng and Liu proved this with the constant
`8` (arXiv:2606.06246) and Lee and Lami with the constant `4` for all `N` together
(arXiv:2609.28440). Lee and Lami ask for the best constant for each fixed `N`. The theorem
`best_constant` says that it is `(1 + √(1 - 2 / N))²` for every `N ≥ 2`.

* `pairError_formula` and `optError_attained`: the two least errors are attained, and the first one
  is given by the formula of Holevo and Helstrom.
* `universal_bound`, `simplex_attains` and `best_constant`: the inequality, a family with equality,
  and the best constant.
* `error_bounds`: a lower and an upper bound for `optError` for every sum `p` of the pair errors.
* `smallest_error` and `largest_error`: the lower bound is the least value of `optError` for every
  possible `p`, and the upper bound is the largest value for small and for large `p`. The range
  between them is empty for `N = 3`. For `N ≥ 4` it is not claimed that the upper bound is attained
  there.
* `three_states`: all possible pairs `(pairSum A, optError A)` for three states form a
  quadrilateral.
* `best_constant_tests`: the same constant in a statement about tests, without states.
* `pretty_good_bound`: a bound for the pretty good measurement, for every number of states.

All matrices are finite. Nothing is assumed beyond the hypotheses written in the statements.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

/-! ## States, tests and measurements -/

section states

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The real part of the trace. For the products below the trace is real. -/
noncomputable def rtr (Z : Matrix d d 𝕜) : ℝ := RCLike.re Z.trace

/-- A test between two states: `0 ≤ M ≤ 1`. `M` is the effect of the answer "first state" and
`1 - M` the effect of the answer "second state". -/
def IsTest (M : Matrix d d 𝕜) : Prop := M.PosSemidef ∧ (1 - M).PosSemidef

/-- Error of the test `M` between the weighted states `A` and `B`: the probability that the state is
`A` and the answer is not `A`, plus the same for `B`. This is `tr A (1 - M) + tr B M`. -/
noncomputable def testError (A B M : Matrix d d 𝕜) : ℝ :=
  rtr (A * (1 - M)) + rtr (B * (1 - (1 - M)))

/-- The least error of a test between the weighted states `A` and `B`. By `pairError_formula` it is
attained and given by the formula of Holevo and Helstrom. -/
noncomputable def pairError (A B : Matrix d d 𝕜) : ℝ :=
  sInf {r | ∃ M : Matrix d d 𝕜, IsTest M ∧ r = testError A B M}

/-- A measurement with outcomes in `ι`. -/
structure IsMeasurement (E : ι → Matrix d d 𝕜) : Prop where
  posSemidef : ∀ i, (E i).PosSemidef
  sum_eq_one : ∑ i, E i = 1

/-- Error of the measurement `E` for the weighted states `A i`: the sum over `i` of the probability
that the state is `i` and the outcome is not `i`. -/
noncomputable def measError (A E : ι → Matrix d d 𝕜) : ℝ :=
  ∑ i, rtr (A i * (1 - E i))

/-- The least error of a measurement for the weighted states `A i`. By `optError_attained` it is
attained. -/
noncomputable def optError (A : ι → Matrix d d 𝕜) : ℝ :=
  sInf {r | ∃ E : ι → Matrix d d 𝕜, IsMeasurement E ∧ r = measError A E}

/-- Trace norm, `tr √(Dᴴ D)`. -/
noncomputable def traceNorm (D : Matrix d d 𝕜) : ℝ := rtr (CFC.sqrt (Dᴴ * D))

/-- `S^(-1/2)`, the inverse taken on the support of `S`: the function `1 / √x`, zero at `0`. -/
noncomputable def invSqrt (S : Matrix d d 𝕜) : Matrix d d 𝕜 := cfc (fun x : ℝ => (√x)⁻¹) S

/-- The pretty good measurement `S^(-1/2) A i S^(-1/2)`, `S = ∑ A i`, with the inverse taken on the
support of `S`. If `S` is singular the operators sum to the projection on the support. Every `A i`
is zero outside of the support, so `measError` is the same for every way to complete the operators
to a measurement. -/
noncomputable def prettyGood (A : ι → Matrix d d 𝕜) (i : ι) : Matrix d d 𝕜 :=
  invSqrt (∑ j, A j) * A i * invSqrt (∑ j, A j)

/-- Tests `F i j` for the pairs `i ≠ j` with `0 ≤ F i j` and `F i j + F j i = 1`. The matrix `F i j`
is the effect of the answer "`j` and not `i`", so it is a test (`IsTest`). The diagonal `F i i`
plays no role. -/
def IsTournament (F : ι → ι → Matrix d d 𝕜) : Prop :=
  ∀ i j, i ≠ j → (F i j).PosSemidef ∧ F i j + F j i = 1

end states

/-! ## The sum of the pair errors -/

section pairSum

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The pairs `(i, j)` with `i < j`. The order is only used to list every pair once. -/
def pairs (ι : Type*) [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  univ.filter fun p => p.1 < p.2

/-- The sum of the least errors over all pairs `i < j`. -/
noncomputable def pairSum (A : ι → Matrix d d 𝕜) : ℝ :=
  ∑ p ∈ pairs ι, pairError (A p.1) (A p.2)

end pairSum

/-! ## The constant and the possible pairs -/

/-- The constant `(1 + √(1 - 2 / N))²` of the regular simplex. -/
noncomputable def simplexConst (N : ℝ) : ℝ := (1 + √(1 - 2 / N)) ^ 2

/-- The pairs (sum of the pair errors, least error) of all families of `N` weighted states with
total trace one, in every finite dimension. Every such family is `w i • ρ i` with density matrices
`ρ i` and the probabilities `w i = tr (A i)`. -/
def errorRegion (N : ℕ) : Set (ℝ × ℝ) :=
  {x | ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : Fin N → Matrix D D ℂ),
    (∀ i, (A i).PosSemidef) ∧ ∑ i, rtr (A i) = 1 ∧ x = (pairSum A, optError A)}

/-- The upper bound for the least error of `N ≥ 3` weighted states with total trace one and sum `p`
of the pair errors, see `error_bounds`. The first of the three numbers is the bound with the best
constant. The second one comes from the same bound for the matrices `H - A i`, where `H` has the
least trace of all matrices with `H ≥ A i` for all `i`. The third one is the error of the best test
for a random pair. -/
noncomputable def regionBound (N p : ℝ) : ℝ :=
  min (simplexConst N * p)
    (min (1 - (1 - √(1 - 2 / N)) / (2 * √(1 - 2 / N)) *
        (simplexConst N - (1 + simplexConst N * p) / (N - 1)))
      (1 - 2 / N + 2 * p / (N * (N - 1))))

/-! ## The theorems -/

/-- **The formula of Holevo and Helstrom.** The least error of a test between two weighted states is
`(tr A + tr B - ‖A - B‖₁) / 2`, and it is attained. -/
theorem pairError_formula {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜] {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    pairError A B = (rtr A + rtr B - traceNorm (A - B)) / 2 ∧
      ∃ M, IsTest M ∧ testError A B M = pairError A B := by
  sorry

/-- The number `optError A` is the least error of a measurement, and a measurement attains it. -/
theorem optError_attained {ι d 𝕜 : Type*} [Fintype ι] [Nonempty ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    (∀ E, IsMeasurement E → optError A ≤ measError A E) ∧
      ∃ E, IsMeasurement E ∧ measError A E = optError A := by
  sorry

/-- **The bound**, for every number `N ≥ 2` of weighted states, all real or complex positive
semidefinite matrices of every finite size and every total trace. -/
theorem universal_bound {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {A : ι → Matrix d d 𝕜} (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ simplexConst (Fintype.card ι) * pairSum A := by
  sorry

/-- **Equality.** For every `N ≥ 2` there are `N` equally likely states in dimension `N - 1` with
equality in the bound. The least error is `1 / N`. In the proof the states are the vertices of a
regular simplex. -/
theorem simplex_attains {N : ℕ} (hN : 2 ≤ N) :
    ∃ A : Fin N → Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ, (∀ i, (A i).PosSemidef) ∧
      (∀ i, rtr (A i) = 1 / N) ∧ optError A = 1 / N ∧ optError A = simplexConst N * pairSum A := by
  sorry

/-- **The best constant.** For every `N ≥ 2` the least number `C` such that
`optError A ≤ C * pairSum A` for all families of `N` positive semidefinite complex matrices of every
size `D` is `(1 + √(1 - 2 / N))²`. This answers the question of Lee and Lami (arXiv:2609.28440, page
3). -/
theorem best_constant {N : ℕ} (hN : 2 ≤ N) :
    IsLeast {C : ℝ | ∀ (D : ℕ) (A : Fin N → Matrix (Fin D) (Fin D) ℂ), (∀ i, (A i).PosSemidef) →
      optError A ≤ C * pairSum A} (simplexConst N) := by
  sorry

/-- **The bounds for every `p`.** For `N ≥ 3` weighted states with total trace one and sum `p` of
the pair errors the least error is at least `2 p / N` and at most `regionBound N p`. -/
theorem error_bounds {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {A : ι → Matrix d d 𝕜} (hι : 3 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    2 * pairSum A / Fintype.card ι ≤ optError A ∧
      optError A ≤ regionBound (Fintype.card ι) (pairSum A) := by
  sorry

/-- **The smallest error** for a given sum `p` of the pair errors is `2 p / N`. Here `p` can be any
number from `0` to `(N - 1) / 2`. For other `p` there is no family with total trace one. -/
theorem smallest_error {N : ℕ} (hN : 1 ≤ N) {p : ℝ} :
    ((∃ e, (p, e) ∈ errorRegion N) ↔ 0 ≤ p ∧ p ≤ ((N : ℝ) - 1) / 2) ∧
      (0 ≤ p → p ≤ ((N : ℝ) - 1) / 2 → IsLeast {e | (p, e) ∈ errorRegion N} (2 * p / N)) := by
  sorry

/-- **The largest error** for a given sum `p` of the pair errors is `regionBound N p`, for `p` in
two ranges. The first range ends at the `p` of the states in `simplex_attains`. In the proof these
are `P i / N` with projections `P i` of rank one, and the second range starts at the `p` of the
states `(1 - P i) / (N (N - 2))`. For `N = 3` both values of `p` are `1 - √3 / 2`, so every possible
`p` is covered. -/
theorem largest_error {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : 0 ≤ p ∧ p ≤ ((N : ℝ) - 1 - √(N * (N - 2))) / 2 ∨
      ((N : ℝ) - 1 - √(N / (N - 2))) / 2 ≤ p ∧ p ≤ ((N : ℝ) - 1) / 2) :
    IsGreatest {e | (p, e) ∈ errorRegion N} (regionBound N p) := by
  sorry

/-- **Three states.** The possible pairs of the sum of the pair errors and the least error form a
quadrilateral. -/
theorem three_states : errorRegion 3 =
    convexHull ℝ {(0, 0), (1 - √3 / 2, 1 / 3), (1 / 2, 1 / 2), (1, 2 / 3)} := by
  sorry

/-- **The best constant for tests.** For every `N ≥ 2` the least number `C` such that for all tests
`F i j` for the pairs, in every dimension, there is one measurement `M` with
`M i ≥ 1 - C * ∑ j ≠ i, F i j` for all `i`, is the same number `(1 + √(1 - 2 / N))²`. -/
theorem best_constant_tests {N : ℕ} (hN : 2 ≤ N) :
    IsLeast {C : ℝ | ∀ (D : ℕ) (F : Fin N → Fin N → Matrix (Fin D) (Fin D) ℂ), IsTournament F →
      ∃ M : Fin N → Matrix (Fin D) (Fin D) ℂ, IsMeasurement M ∧
        ∀ i, (M i - (1 - C • ∑ j ∈ univ.erase i, F i j)).PosSemidef} (simplexConst N) := by
  sorry

/-- **The pretty good measurement.** For `N ≥ 2` weighted states with total trace one its error is
at most `u / (1 + u)` with `u = 4 p (1 - p / (N - 1))`, where `p` is the sum of the pair errors. In
particular it is at most `4 p`. It is at least the least error. -/
theorem pretty_good_bound {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {A : ι → Matrix d d 𝕜} (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) {u : ℝ}
    (hu : u = 4 * pairSum A * (1 - pairSum A / (Fintype.card ι - 1))) :
    optError A ≤ measError A (prettyGood A) ∧ measError A (prettyGood A) ≤ u / (1 + u) ∧
      measError A (prettyGood A) ≤ 4 * pairSum A := by
  sorry

end PairErrors
