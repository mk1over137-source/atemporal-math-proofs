-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedEquivalence
public import WeightedWeightDerivative

@[expose] public section

/-! # Weak equations with and without exterior confinement -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {P : Profiles} {p q : Space n} {u φ : Space n → ℝ} {D : Domain n}

/-- Signed difference of the two obstacle violations. -/
def reaction (P : Profiles) (p q : Space n) (u : Space n → ℝ) (x : Space n) : ℝ :=
  max (P.L ‖x - p‖ - u x) 0 - max (u x - P.U ‖x - q‖) 0

theorem reaction_cont (P : Profiles) (p q : Space n) (hu : Continuous u) :
    Continuous (reaction P p q u) := by
  have hL := P.hL.continuous
  have hU := P.hU.continuous
  unfold reaction
  fun_prop

theorem reaction_bound (hu : P.Good u) (p q x : Space n) :
    ‖reaction P p q u x‖ ≤ P.s := by
  have h := (hu.2 x).1.trans (hu.2 x).2
  rw [reaction, Real.norm_eq_abs, abs_le]
  constructor
  · have h₁ := max_le ((sub_le_self (u x) (P.bU ‖x - q‖).1).trans (hu.2 x).2) h
    linarith only [h₁, le_max_right (P.L ‖x - p‖ - u x) 0]
  · exact (sub_le_self _ (le_max_right ..)).trans
      (max_le ((sub_le_self _ (hu.2 x).1).trans (P.bL _).2) h)

theorem reaction_tendsto (P : Profiles) (p q : Space n) {f : ℕ → Space n → ℝ} {x : Space n}
    (ht : Tendsto (fun j => f j x) atTop (𝓝 (u x))) :
    Tendsto (fun j => reaction P p q (f j) x) atTop (𝓝 (reaction P p q u x)) :=
  ((tendsto_const_nhds.sub ht).max tendsto_const_nhds).sub
    ((ht.sub tendsto_const_nhds).max tendsto_const_nhds)

/-- Weak drift equation in Lebesgue measure before changing tests. -/
def DriftEquation (F : Space n → Space n) (P : Profiles) (l : ℝ) (p q : Space n)
    (u : Space n → ℝ) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, fderiv ℝ u x (gradient φ x)) + (∫ x, φ x * fderiv ℝ u x (F x)) =
      l * ∫ x, φ x * reaction P p q u x

/-- Compact ambient tests, with no boundary restriction when the weight is cut off. -/
def WeightedEquation (w : Space n → ℝ) (P : Profiles) (l : ℝ) (p q : Space n)
    (u : Space n → ℝ) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, w x * fderiv ℝ u x (gradient φ x)) =
      l * ∫ x, w x * φ x * reaction P p q u x

/-- Dirichlet pairing of two covectors using the Euclidean metric. -/
def pairGrad (A B : Space n →L[ℝ] ℝ) := A ((InnerProductSpace.toDual ℝ (Space n)).symm B)

/-- Neumann equation on the ball, tested by every distributional H¹ pair. -/
def NeumannEquation (D : Domain n) (P : Profiles) (l : ℝ) (p q : Space n)
    (u : Space n → ℝ) : Prop :=
  ∀ (v : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ), BallWeak D.B v G →
    (∫ x, D.w x * pairGrad (fderiv ℝ u x) (G x)) =
      l * ∫ x, D.w x * reaction P p q u x * v x

theorem pairGrad_sum (A B : Space n →L[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    pairGrad A B = ∑ i, A (b i) * B (b i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let z := (InnerProductSpace.toDual ℝ (Space n)).symm B
  change A z = _
  rw [← b.sum_repr z, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, b.repr_apply_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply, mul_comm]

end Weighted
