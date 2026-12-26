-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import PairTournament
public import PairOptimal

/-!
# The sharp constant for reducing quantum state discrimination to pairs: the proofs

The statements are those of `Challenge.lean`. The definitions are in `PairDefinitions.lean`, which
repeats those of `Challenge.lean` word for word.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

/-- The states of the regular simplex are equally likely. -/
private lemma rtr_frameStates_simplex {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    rtr (frameStates (realVec ℂ (simplexVec n)) i) = 1 / ((n : ℝ) + 1) := by
  have h : star (realVec ℂ (simplexVec n) i) ⬝ᵥ realVec ℂ (simplexVec n) i = 1 :=
    realVec_simplexVec hn i
  rw [frameStates, rtr_smul, rtr, trace_vecMulVec, dotProduct_comm, h]
  simp

/-! ## The theorems -/

/-- **The formula of Holevo and Helstrom.** The least error of a test between two weighted states is
`(tr A + tr B - ‖A - B‖₁) / 2`, and it is attained. -/
theorem pairError_formula {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜] {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    pairError A B = (rtr A + rtr B - traceNorm (A - B)) / 2 ∧
      ∃ M, IsTest M ∧ testError A B M = pairError A B := by
  exact pairError_eq hA hB

/-- The number `optError A` is the least error of a measurement, and a measurement attains it. -/
theorem optError_attained {ι d 𝕜 : Type*} [Fintype ι] [Nonempty ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    (∀ E, IsMeasurement E → optError A ≤ measError A E) ∧
      ∃ E, IsMeasurement E ∧ measError A E = optError A := by
  exact ⟨fun _ hE => optError_le hA hE, exists_optimal hA⟩

/-- **The bound**, for every number `N ≥ 2` of weighted states, all real or complex positive
semidefinite matrices of every finite size and every total trace. -/
theorem universal_bound {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {A : ι → Matrix d d 𝕜} (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ simplexConst (Fintype.card ι) * pairSum A := by
  exact optError_le_simplexConst_mul hι hA

/-- **Equality.** For every `N ≥ 2` there are `N` equally likely states in dimension `N - 1` with
equality in the bound. The least error is `1 / N`. In the proof the states are the vertices of a
regular simplex. -/
theorem simplex_attains {N : ℕ} (hN : 2 ≤ N) :
    ∃ A : Fin N → Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ, (∀ i, (A i).PosSemidef) ∧
      (∀ i, rtr (A i) = 1 / N) ∧ optError A = 1 / N ∧ optError A = simplexConst N * pairSum A := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨h1, h2⟩ := optError_simplexVec ℂ (n := n) (by omega)
  rw [Nat.cast_add_one]
  refine ⟨frameStates (realVec ℂ (simplexVec n)),
    fun _ => (posSemidef_vecMulVec_self_star _).smul (by positivity), fun i => ?_, h1,
    h1.trans h2.symm⟩
  rw [rtr_frameStates_simplex (by omega)]

/-- **The best constant.** For every `N ≥ 2` the least number `C` such that
`optError A ≤ C * pairSum A` for all families of `N` positive semidefinite complex matrices of every
size `D` is `(1 + √(1 - 2 / N))²`. This answers the question of Lee and Lami (arXiv:2609.28440, page
3). -/
theorem best_constant {N : ℕ} (hN : 2 ≤ N) :
    IsLeast {C : ℝ | ∀ (D : ℕ) (A : Fin N → Matrix (Fin D) (Fin D) ℂ), (∀ i, (A i).PosSemidef) →
      optError A ≤ C * pairSum A} (simplexConst N) := by
  exact isLeast_simplexConst hN

/-- **The bounds for every `p`.** For `N ≥ 3` weighted states with total trace one and sum `p` of
the pair errors the least error is at least `2 p / N` and at most `regionBound N p`. -/
theorem error_bounds {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {A : ι → Matrix d d 𝕜} (hι : 3 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    2 * pairSum A / Fintype.card ι ≤ optError A ∧
      optError A ≤ regionBound (Fintype.card ι) (pairSum A) := by
  exact optError_bounds hι hA h1

/-- **The smallest error** for a given sum `p` of the pair errors is `2 p / N`. Here `p` can be any
number from `0` to `(N - 1) / 2`. For other `p` there is no family with total trace one. -/
theorem smallest_error {N : ℕ} (hN : 1 ≤ N) {p : ℝ} :
    ((∃ e, (p, e) ∈ errorRegion N) ↔ 0 ≤ p ∧ p ≤ ((N : ℝ) - 1) / 2) ∧
      (0 ≤ p → p ≤ ((N : ℝ) - 1) / 2 → IsLeast {e | (p, e) ∈ errorRegion N} (2 * p / N)) := by
  refine ⟨⟨fun ⟨e, he⟩ => fst_mem_of_mem_errorRegion he, fun h => ?_⟩, isLeast_errorRegion hN⟩
  exact ⟨_, (isLeast_errorRegion hN h.1 h.2).1⟩

/-- **The largest error** for a given sum `p` of the pair errors is `regionBound N p`, for `p` in
two ranges. The first range ends at the `p` of the states in `simplex_attains`. In the proof these
are `P i / N` with projections `P i` of rank one, and the second range starts at the `p` of the
states `(1 - P i) / (N (N - 2))`. For `N = 3` both values of `p` are `1 - √3 / 2`, so every possible
`p` is covered. -/
theorem largest_error {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : 0 ≤ p ∧ p ≤ ((N : ℝ) - 1 - √(N * (N - 2))) / 2 ∨
      ((N : ℝ) - 1 - √(N / (N - 2))) / 2 ≤ p ∧ p ≤ ((N : ℝ) - 1) / 2) :
    IsGreatest {e | (p, e) ∈ errorRegion N} (regionBound N p) := by
  exact isGreatest_errorRegion hN hp

/-- **Three states.** The possible pairs of the sum of the pair errors and the least error form a
quadrilateral. -/
theorem three_states : errorRegion 3 =
    convexHull ℝ {(0, 0), (1 - √3 / 2, 1 / 3), (1 / 2, 1 / 2), (1, 2 / 3)} := by
  exact errorRegion_three

/-- **The best constant for tests.** For every `N ≥ 2` the least number `C` such that for all tests
`F i j` for the pairs, in every dimension, there is one measurement `M` with
`M i ≥ 1 - C * ∑ j ≠ i, F i j` for all `i`, is the same number `(1 + √(1 - 2 / N))²`. -/
theorem best_constant_tests {N : ℕ} (hN : 2 ≤ N) :
    IsLeast {C : ℝ | ∀ (D : ℕ) (F : Fin N → Fin N → Matrix (Fin D) (Fin D) ℂ), IsTournament F →
      ∃ M : Fin N → Matrix (Fin D) (Fin D) ℂ, IsMeasurement M ∧
        ∀ i, (M i - (1 - C • ∑ j ∈ univ.erase i, F i j)).PosSemidef} (simplexConst N) := by
  exact isLeast_tournamentConst hN

/-- **The pretty good measurement.** For `N ≥ 2` weighted states with total trace one its error is
at most `u / (1 + u)` with `u = 4 p (1 - p / (N - 1))`, where `p` is the sum of the pair errors. In
particular it is at most `4 p`. It is at least the least error. -/
theorem pretty_good_bound {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {A : ι → Matrix d d 𝕜} (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) {u : ℝ}
    (hu : u = 4 * pairSum A * (1 - pairSum A / (Fintype.card ι - 1))) :
    optError A ≤ measError A (prettyGood A) ∧ measError A (prettyGood A) ≤ u / (1 + u) ∧
      measError A (prettyGood A) ≤ 4 * pairSum A := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h := prettyGood_le_tradeoff hι hA h1
  have h4 := tradeoff_le_div hι hA h1
  have hp := pairSum_nonneg hA
  refine ⟨optError_le_prettyGood hA, by rw [hu]; exact h, (h.trans h4).trans ?_⟩
  exact div_le_self (by positivity) (by linarith)

end PairErrors
