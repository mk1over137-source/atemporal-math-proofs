-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedGreenBase
public import WeightedHarmonic

@[expose] public section

/-! # Splitting the dipole integral into two ordinary divergences -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {K : ℝ≥0} {δ R : ℝ} {p e x : Space n} {u : Space n → ℝ}

private theorem pair_field (A B : Space n →L[ℝ] ℝ) (v : Space n)
    (h : ∀ z, B z = ⟪v, z⟫_ℝ) : pairGrad A B = A v := by
  have hb : B = InnerProductSpace.toDual ℝ (Space n) v := by
    ext z
    exact h z
  rw [pairGrad, hb, LinearIsometryEquiv.symm_apply_apply]

private theorem paired_inside (ha : DifferentiableAt ℝ u x) (hx : ‖x - p‖ < δ)
    (e : Space n) (s : ℝ) :
    pairGrad (fderiv ℝ u x) (fderiv ℝ (dipole δ p e) x) =
      axialDiv (fun y => (u y - s) • ((δ ^ n)⁻¹ • e)) x := by
  have hf := div_product ha (differentiableAt_const ((δ ^ n)⁻¹ • e)) s
  rw [pair_field _ _ _ (dipole_inner hx e)]
  simpa [axialDiv] using hf.symm

private theorem paired_outside (ha : DifferentiableAt ℝ u x) (hδ : 0 < δ)
    (hx : δ < ‖x - p‖) (e : Space n) (s : ℝ) :
    pairGrad (fderiv ℝ u x) (fderiv ℝ (dipole δ p e) x) =
      axialDiv (fun y => (u y - s) • dipoleField δ p e y) x := by
  have hz : axialDiv (dipoleField δ p e) x = 0 := dipoleField_divergence hδ hx e
  rw [div_product ha (field_differentiable hδ hx e), hz, mul_zero, zero_add]
  exact pair_field _ _ _ (dipole_outer hδ hx e)

/-- The extended exterior field is subtracted on the inner ball. -/
theorem dipole_split (hu : LipschitzWith K u) (hδ : 0 < δ) (p e : Space n) (s : ℝ) :
    let G := axialDiv (fun y => (u y - s) • dipoleField δ p e y)
    let H := axialDiv (fun y => (u y - s) • ((δ ^ n)⁻¹ • e))
    (fun x => pairGrad (fderiv ℝ u x) (fderiv ℝ (dipole δ p e) x)) =ᵐ[volume]
      G + (ball p δ).indicator (H - G) := by
  intro G H
  have hs : ∀ᵐ x : Space n, x ∉ sphere p δ := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using volume.addHaar_sphere_of_ne_zero p hδ.ne'
  filter_upwards [hu.ae_differentiableAt, hs] with x h hx
  rw [mem_sphere, dist_eq_norm] at hx
  rw [Pi.add_apply]
  rcases lt_or_gt_of_ne hx with hi | ho
  · rw [indicator_of_mem (mem_ball.mpr (by rwa [dist_eq_norm])), Pi.sub_apply,
      add_sub_cancel]
    exact paired_inside h hi e s
  rw [indicator_of_notMem (mt mem_ball.mp (by rw [dist_eq_norm]; exact ho.not_gt)), add_zero]
  exact paired_outside h hδ ho e s

end Weighted
