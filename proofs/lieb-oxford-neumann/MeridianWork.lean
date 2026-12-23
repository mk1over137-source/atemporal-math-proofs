module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianIntegral

@[expose] public section

/-!
# Work of a localized translation

On every concentric shell the derivative of the transformed energy
density is a constant multiple of the angular derivative of P. The
fundamental theorem of calculus and constancy along the axis reduce
the work to the traction, independently of the cutoff width.
-/

open Metric Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ
variable {B r t δ R c z a b σ τ : ℝ} {x : H}
namespace MeridianData
variable (D : MeridianData B r t δ)

/-- The angular primitive is the stress potential multiplied by the
negative radial slope of the translation profile. -/
theorem sweep_rate (L : D.Mechanics) (hc : c = r ∨ c = -t) (κ : ℝ)
    (hR : R ∈ D.radii) (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun w => -κ * D.P (sweep c (R,w))) (D.densityRate L c κ 0 (R,z)) z := by
  have hp := (D.radius_bounds hR).1
  have hz' : c+R*z ∈ Ioo (c-R) (c+R) :=
    ⟨by nlinarith [mul_lt_mul_of_pos_left hz.1 hp],
      by nlinarith [mul_lt_mul_of_pos_left hz.2 hp]⟩
  have h := ((D.arc_deriv (D.shell_arc hc hR) hz').comp z
    (((hasDerivAt_id' z).const_mul R).const_add c)).const_mul (-κ)
  have hm := D.sweep_mem hc (show (R,z) ∈ D.band from ⟨hR,Ioo_subset_Icc_self hz⟩)
  convert! h using 1
  simp only [densityRate,pullGrad,sliceGrad,loadVec,axialJac,zero_mul,
    zero_smul,sub_zero,add_zero,one_pow,div_one,one_mul]
  rw [L.base _ hm,L.slope _ hm]
  simp only [arcRate,sweep,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  field_simp
  ring

theorem angular_work (L : D.Mechanics) (hc : c = r ∨ c = -t)
    (κ : ℝ) (hR : R ∈ D.radii) :
    (∫ z in Icc (-1:ℝ) 1, D.densityRate L c κ 0 (R,z)) = -κ * D.traction c := by
  have hm : MapsTo (fun z => (R,z)) (Icc (-1:ℝ) 1) D.band := fun _ hz => ⟨hR,hz⟩
  have hcont : ContinuousOn (fun z => -κ * D.P (sweep c (R,z))) (Icc (-1:ℝ) 1) :=
    continuousOn_const.mul ((D.continuous.comp' (sweep_continuous c).continuousOn
      (D.sweep_mem hc)).comp' (continuous_const.prodMk continuous_id').continuousOn hm)
  have hr := (D.rate_continuous L hc κ).comp'
    (continuous_const.prodMk continuous_id').continuousOn hm
  have hi : IntervalIntegrable (fun z => D.densityRate L c κ 0 (R,z)) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact hr
  have hi' := D.traction_integrable L hc
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont
      (fun _ hz => D.sweep_rate L hc κ hR hz) hi, ← mul_sub]
  simp only [sweep,mul_one,mul_neg_one,← sub_eq_add_neg,meridianArc_left,meridianArc_right]
  rw [D.shell_difference hc hR hi']

theorem band_work (L : D.Mechanics) (hc : c = r ∨ c = -t) (σ : ℝ) :
    (∫ p in D.band, D.densityRate L c (-σ / D.width) 0 p) = σ * D.traction c := by
  let κ := -σ / D.width
  have hi : IntegrableOn (D.densityRate L c κ 0)
      (D.radii ×ˢ Icc (-1:ℝ) 1) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (D.rate_continuous L hc κ).integrableOn_compact D.band_compact
  unfold band
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
  calc
    _ = ∫ _ in D.radii, -κ * D.traction c := by
      apply setIntegral_congr_fun isCompact_Icc.measurableSet
      exact fun _ hR => D.angular_work L hc κ hR
    _ = σ * D.traction c := by
      unfold radii
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (show δ + D.width ≤ δ + 2 * D.width by linarith [D.width_pos]),
        intervalIntegral.integral_const,smul_eq_mul]
      unfold κ
      have hw := D.width_pos
      field_simp
      ring

theorem work_deriv (L : D.Mechanics) (hc : c = r ∨ c = -t) (σ : ℝ) :
    HasDerivAt (D.work L c σ) (3*σ*D.traction c) 0 := by
  have h := (D.integrate_rate L hc (-σ / D.width)).const_mul 3
  rw [D.band_work L hc σ, ← mul_assoc] at h
  exact h

local notation "X" => (ℝ × ℝ) × (ℝ × ℝ)

/-- Only the competitor inequality for the explicit transformed energy
is required. The derivative of the trial curve is a conclusion. -/
theorem workVariation {K : Set X} {n : ℕ} {x : X} (L : D.Mechanics)
    (hc : c = r ∨ c = -t) (σ : ℝ)
    (htrial : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∃ y ∈ K, poleScore n y ≤ poleScore n x + D.work L c σ τ) :
    poleVariation K n x (3*σ*D.traction c) := by
  exact ⟨fun τ => poleScore n x + D.work L c σ τ, by simp,
    (D.work_deriv L hc σ).const_add _, htrial⟩

end MeridianData
end Neumann
