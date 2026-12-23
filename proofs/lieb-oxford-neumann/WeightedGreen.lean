-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedGreenSplit
public import WeightedSurface
public import WeightedGauss

@[expose] public section

/-! # Green formula on nested balls and the interface term -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {K : ℝ≥0} {δ R r t s η : ℝ} {p e : Space n} {u : Space n → ℝ}

private theorem combine_divergences {f : Space n → ℝ} {F G : Space n → Space n}
    (hF : LocallyLipschitz F) (hG : LocallyLipschitz G) (hR : 0 < R) (hδ : 0 < δ)
    (hsub : ball p δ ⊆ ball (0 : Space n) R)
    (hf : f =ᵐ[volume] axialDiv F + (ball p δ).indicator (axialDiv G - axialDiv F)) :
    IntegrableOn f (ball 0 R) ∧
    (∫ x in ball 0 R, f x) = surface 0 R F + (surface p δ G - surface p δ F) := by
  have h₁ := div_on_ball hF 0 R
  have h₂ := div_on_ball hF p δ
  have h₃ := div_on_ball hG p δ
  have h₄ := (h₃.sub h₂).integrable_indicator measurableSet_ball
  refine ⟨(h₁.add h₄.integrableOn).congr (ae_restrict_of_ae hf.symm), ?_⟩
  have hg : (∫ x in ball 0 R, axialDiv F x) = surface 0 R F := ball_divergence hR hF
  have hg' : (∫ x in ball p δ, axialDiv F x) = surface p δ F := ball_divergence hδ hF
  have hh : (∫ x in ball p δ, axialDiv G x) = surface p δ G := ball_divergence hδ hG
  rw [integral_congr_ae (ae_restrict_of_ae hf), integral_add' h₁ h₄.integrableOn,
    setIntegral_indicator measurableSet_ball, inter_eq_right.mpr hsub,
    integral_sub' h₃ h₂, hg, hg', hh]

/-- The exterior normal contribution is nonpositive. The remaining jump
can be bounded by the trace deviation on the inner sphere alone. -/
theorem dipole_ball_bound (hn : 1 ≤ n) (hr : 0 ≤ r) (ht : 0 ≤ t) (hd : 0 < δ)
    (hR : r + δ < R) (he : ‖e‖ = 1) (ho : Ordered r t e u) (hu : LipschitzWith K u)
    (hη : 0 < η) (hh : ∀ x, ‖x - r • e‖ = δ → |u x - s| ≤ η) :
    let f := fun x => pairGrad (fderiv ℝ u x) (fderiv ℝ (dipole δ (r • e) e) x)
    IntegrableOn f (ball 0 R) ∧ (∫ x in ball 0 R, f x) ≤ surfaceConst n δ * η := by
  have hsub : ball (r • e) δ ⊆ ball 0 R := by
    intro x hx
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hx
    have hy := norm_sub_norm_le x (r • e)
    rw [norm_smul_of_nonneg hr, he, mul_one] at hy
    linarith only [hx, hy, hR]
  have hf := loc_smul hu (dipoleField_locallyLipschitz hd (r • e) e) s
  have hg := loc_smul hu (LipschitzWith.const ((δ ^ n)⁻¹ • e)).locallyLipschitz s
  obtain ⟨hi, hi'⟩ := combine_divergences hf hg ((add_pos_of_nonneg_of_pos hr hd).trans hR)
    hd hsub (dipole_split hu hd (r • e) e s)
  refine ⟨hi, hi'.trans_le ?_⟩
  exact (add_le_of_nonpos_left (surface_outer hn hr ht hd hR he ho hu.continuous s)).trans
    (surface_inner hn hd he hu.continuous hη hh)

end Weighted
