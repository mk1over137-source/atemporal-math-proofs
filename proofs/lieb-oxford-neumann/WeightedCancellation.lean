-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedEquation

@[expose] public section

/-! # The exponential change of test functions -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι]
  {P : Profiles} {p q : Space n} {u φ : Space n → ℝ} {l : ℝ} {K : ℝ≥0}

private theorem int_apply (hu : LipschitzWith K u) {V : Space n → Space n}
    (hv : Continuous V) (hc : HasCompactSupport V) :
    Integrable (fun x => fderiv ℝ u x (V x)) := by
  have he : Continuous (fun a : (Space n →L[ℝ] ℝ) × Space n => a.1 a.2) :=
    continuous_fst.clm_apply continuous_snd
  have hi := hv.integrable_of_hasCompactSupport hc (μ := volume)
  refine (hi.norm.const_mul (K : ℝ)).mono' (he.measurable.comp_aemeasurable
    ((measurable_fderiv ℝ u).aemeasurable.prodMk hv.aemeasurable)).aestronglyMeasurable ?_
  exact .of_forall fun x => ((fderiv ℝ u x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _))

private theorem int_grad (hu : LipschitzWith K u) (hd : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : Integrable (fun x => fderiv ℝ u x (gradient φ x)) := by
  let R := (InnerProductSpace.toDual ℝ (Space n)).symm
  exact int_apply hu (R.continuous.comp (hd.continuous_fderiv one_ne_zero))
    ((hc.fderiv ℝ).comp_left (map_zero R))

/-- Test by the product of the density and the original test. The two drift
terms cancel pointwise, before taking any limit in the exterior coefficient. -/
theorem Shells.toWeighted (S : Shells ι) (hu : LipschitzWith K u)
    (he : DriftEquation S.force P l p q u) : WeightedEquation S.weight P l p q u := by
  intro φ hd hc
  have ht : ContDiff ℝ 1 (S.weight * φ) := S.c1_weight.mul hd
  have hs : HasCompactSupport (S.weight * φ) := hc.mul_left
  have hi : Integrable (fun x : Space n => S.weight x * φ x * fderiv ℝ u x (S.force x)) := by
    have h := int_apply hu (ht.continuous.smul S.cont_force) hs.smul_right
    change Integrable (fun x => fderiv ℝ u x ((S.weight x * φ x) • S.force x)) at h
    simpa only [map_smul, smul_eq_mul] using h
  have h := he _ ht hs
  simp only [Pi.mul_apply] at h
  rw [← integral_add (int_grad hu ht hs) hi] at h
  simp only [S.cancel_weight hd] at h
  exact h

end Weighted
