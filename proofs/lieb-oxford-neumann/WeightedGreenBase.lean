-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedHarmonicBase
public import WeightedLayer

@[expose] public section

/-! # Green identities for a regularized dipole -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {F : Space n → Space n} {u : Space n → ℝ} {x p e : Space n}
  {K : ℝ≥0} {R δ : ℝ}

/-- The trace in the canonical orthonormal basis. -/
def axialDiv (F : Space n → Space n) (x : Space n) :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  ∑ i, ⟪fderiv ℝ F x (b i), b i⟫_ℝ

theorem loc_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {F : E → E} (hu : LipschitzWith K u) (hF : LocallyLipschitz F) (s : ℝ) :
    LocallyLipschitz (fun y => (u y - s) • F y) := by
  have h : ContDiff ℝ 1 (fun y : ℝ × E => (y.1 - s) • y.2) := by fun_prop
  exact h.locallyLipschitz.comp (hu.locallyLipschitz.prodMk hF)

theorem div_product (hu : DifferentiableAt ℝ u x) (hF : DifferentiableAt ℝ F x)
    (s : ℝ) : axialDiv (fun y => (u y - s) • F y) x =
      (u x - s) * axialDiv F x + fderiv ℝ u x (F x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hm : fderiv ℝ u x (F x) = ∑ i, fderiv ℝ u x (b i) * ⟪F x, b i⟫_ℝ := by
    conv_lhs => rw [← b.sum_repr (F x), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, b.repr_apply_apply, real_inner_comm, mul_comm]
  have hf := (hu.hasFDerivAt.sub_const s).smul hF.hasFDerivAt
  rw [hm]
  unfold axialDiv
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show fderiv ℝ (fun y => (u y - s) • F y) x = _ from hf.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left]
  rfl

theorem div_on_ball (hF : LocallyLipschitz F) (p : Space n) (R : ℝ) :
    IntegrableOn (axialDiv F) (ball p R) := by
  obtain ⟨J, hj⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p R) hF.locallyLipschitzOn
  obtain ⟨g, hg, he⟩ := hj.extend_finite_dimension
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  unfold axialDiv
  apply integrable_finsetSum
  intro i _
  have hm : Measurable (fun x => fderiv ℝ F x (b i)) :=
    (ContinuousLinearMap.apply ℝ (Space n) (b i)).continuous.measurable.comp
      (measurable_fderiv ℝ F)
  have h := integrableOn_const (μ := volume) (s := ball p R)
    (C := ((lipschitzExtensionConstant (Space n) * J : ℝ≥0) : ℝ)) measure_ball_lt_top.ne
  refine h.mono' (hm.aestronglyMeasurable.inner aestronglyMeasurable_const) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have he' : F =ᶠ[𝓝 x] g := (isOpen_ball.eventually_mem hx).mono fun _ h =>
    he (ball_subset_closedBall h)
  rw [he'.fderiv_eq, Real.norm_eq_abs]
  have ht := (fderiv ℝ g x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hg) (b i)
  simpa only [b.norm_eq_one, mul_one] using
    (abs_real_inner_le_norm (fderiv ℝ g x (b i)) (b i)).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

end Weighted
