-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedWeightDerivative

@[expose] public section

/-! # Radial first variations under isometries and subtraction -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {K J : ℝ≥0} {u v : Space n → ℝ}

/-- Unnormalized radial derivative over a ball. -/
def radialMoment (D : Domain n) (u : Space n → ℝ) (c : Space n) (r : ℝ) :=
  ∫ x in ball c r, D.w x * fderiv ℝ u x (x - c)

theorem radial_integrable (D : Domain n) (hu : LipschitzWith K u) (c : Space n) (r : ℝ) :
    IntegrableOn (fun x => D.w x * fderiv ℝ u x (x - c)) (ball c r) := by
  have he : Continuous (fun z : (Space n →L[ℝ] ℝ) × Space n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : Measurable (fun x => fderiv ℝ u x (x - c)) :=
    he.measurable.comp ((measurable_fderiv ℝ u).prodMk (measurable_id.sub_const c))
  refine (D.int.integrableOn.mul_const ((K : ℝ) * r)).mono'
    (D.int.integrableOn.1.mul hm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (D.nn x)]
  apply mul_le_mul_of_nonneg_left _ (D.nn x)
  apply ((fderiv ℝ u x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu) _).trans
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact le_of_lt hx) K.coe_nonneg

theorem radial_isometry (D : Domain n) (R : Space n ≃ₗᵢ[ℝ] Space n)
    (u : Space n → ℝ) (c : Space n) (r : ℝ) :
    radialMoment D (u ∘ R) c r = radialMoment D u (R c) r := by
  have h := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
    (fun x => D.w x * fderiv ℝ u x (x - R c)) (ball (R c) r)
  rw [R.isometry.preimage_ball] at h
  refine Eq.trans (setIntegral_congr_fun measurableSet_ball ?_) h
  intro x _
  have hw : D.w (R x) = D.w x :=
    le_antisymm (D.anti _ _ (R.norm_map x).ge) (D.anti _ _ (R.norm_map x).le)
  have hd : fderiv ℝ (u ∘ R) x = (fderiv ℝ u (R x)).comp (R : Space n →L[ℝ] Space n) :=
    R.toContinuousLinearEquiv.comp_right_fderiv
  dsimp only
  rw [hw, hd, ← map_sub]
  rfl

theorem radial_sub (D : Domain n) (hu : LipschitzWith K u) (hv : LipschitzWith J v)
    (c : Space n) (r : ℝ) :
    radialMoment D (u - v) c r = radialMoment D u c r - radialMoment D v c r := by
  unfold radialMoment
  rw [← integral_sub (radial_integrable D hu c r) (radial_integrable D hv c r)]
  refine setIntegral_congr_ae measurableSet_ball ?_
  filter_upwards [hu.ae_differentiableAt, hv.ae_differentiableAt] with x hx hy
  intro _
  rw [fderiv_sub hx hy, sub_apply, mul_sub]

theorem radial_const_sub (D : Domain n) (s : ℝ) (v : Space n → ℝ) (c : Space n) (r : ℝ) :
    radialMoment D (fun x => s - v x) c r = -radialMoment D v c r := by
  simp only [radialMoment, fderiv_const_sub, neg_apply, mul_neg, integral_neg]

end Weighted
