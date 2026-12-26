-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import Mathlib

/-!
# Definitions

These are the definitions of `Challenge.lean`, word for word.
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

end PairErrors
