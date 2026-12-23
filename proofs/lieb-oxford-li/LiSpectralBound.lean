module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiSpectralMean

@[expose] public section

/-!
# Averaged ball energy bounds spherical jumps

The frequency multiplier comparison bounds the spherical average by a weighted integral over
ball scales.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

open Real
variable {g : R3 → ℝ}
local notation "α₀" => (Ioo (0:ℝ) (4/7))

/-- Weighted mean of pairwise ball jumps over the retained interval of scale factors. -/
def band (g : R3 → ℝ) (t : ℝ) :=
  1/4 * ∫ a in α₀, (1-a^4)*ballJump g (a*t)

/-- A squared translation difference has nonnegative integral. -/
theorem jump_nn (g : R3 → ℝ) (v : R3) : 0 ≤ jump g v :=
  integral_nonneg fun _ => sq_nonneg _

/-- Both the ball jump and its weight are nonnegative on the integration interval. -/
theorem band_nn (g : R3 → ℝ) (t : ℝ) : 0 ≤ band g t := by
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo ?_)
  intro a ha
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ha.1.le (ha.2.le.trans (by norm_num))))
    (integral_nonneg fun _ => jump_nn _ _)

/-- Express the weighted ball energy as the integral of the multiplier times the spectrum. -/
theorem band_spectral (h1 : Integrable g) (h2 : MemLp g 2) (t : ℝ) :
    IntegrableOn (fun a => (1-a^4)*ballJump g (a*t)) α₀ ∧
    Integrable (fun ξ => M (t*(2*π*‖ξ‖))*spectrum g ξ) ν ∧
    band g t = ∫ ξ, M (t*(2*π*‖ξ‖))*spectrum g ξ ∂ν := by
  let f := fun (a : ℝ) (ξ : R3) =>
    1/4 * ((1-a^4) * (2*(1-W (a*t*(2*π*‖ξ‖))^2)*spectrum g ξ))
  have hmc : Continuous (spectrum g) := (spec_continuous h1.ofReal).norm.pow 2
  have hf : Integrable (Function.uncurry f) ((volume.restrict α₀).prod ν) := by
    apply ((spec_integrable h1 h2).comp_snd (volume.restrict α₀)).mono'
    · have hw := W_continuous
      unfold f Function.uncurry
      fun_prop
    have ha : ∀ᵐ p ∂(volume.restrict α₀).prod ν, p.1 ∈ α₀ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [ha] with p hp
    have h0 : 0 ≤ 1-p.1^4 := sub_nonneg.mpr (pow_le_one₀ hp.1.le (hp.2.le.trans (by norm_num)))
    have hW : 0 ≤ 1-W (p.1*t*(2*π*‖p.2‖))^2 :=
      sub_nonneg.mpr (by simpa [sq_abs] using pow_le_one₀ (abs_nonneg _) (W_bound (p.1*t*(2*π*‖p.2‖))) (n:=2))
    have hs : 0 ≤ spectrum g p.2 := sq_nonneg _
    simp only [Function.uncurry, f,Real.norm_of_nonneg (by positivity :
      0 ≤ 1/4*((1-p.1^4)*(2*(1-W (p.1*t*(2*π*‖p.2‖))^2)*spectrum g p.2)))]
    rw [← mul_assoc _ _ (spectrum g _), ← mul_assoc _ _ (spectrum g _)]
    apply mul_le_of_le_one_left hs
    have hx := mul_le_mul (show 1-p.1^4 ≤ 1 by nlinarith [sq_nonneg (p.1^2)])
      (show 2*(1-W (p.1*t*(2*π*‖p.2‖))^2) ≤ 2 by nlinarith [sq_nonneg (W (p.1*t*(2*π*‖p.2‖)))])
      (by positivity) zero_le_one
    linarith
  have hl (a : ℝ) : (∫ ξ, f a ξ ∂ν) = 1/4*((1-a^4)*ballJump g (a*t)) := by
    rw [(ball_jump h1 h2 _).2, ← integral_const_mul, ← integral_const_mul]
  have hr (ξ : R3) : (∫ a in α₀, f a ξ) = M (t*(2*π*‖ξ‖))*spectrum g ξ := by
    unfold M
    rw [mul_assoc,← integral_mul_const,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    unfold f
    rw [mul_assoc a t]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h := hf.integral_prod_left.const_mul 4
    apply h.congr
    filter_upwards with a
    change 4 * (∫ ξ, f a ξ ∂ν) = _
    rw [hl]
    ring
  · exact hf.integral_prod_right.congr (ae_of_all _ hr)
  · have he := integral_integral_swap hf
    simp_rw [hl,hr,integral_const_mul] at he
    exact he

/-- Bound the spherical jump at radius `B * t` by the weighted ball energy at scale `t`. -/
theorem spectral_bound (h1 : Integrable g) (h2 : MemLp g 2) {B t : ℝ}
    (hB : 5/4 ≤ B) (ht : 0 ≤ t) :
    (∫ ω : Sphere3, jump g ((B*t) • ω.val) ∂unitSphereMeasure) ≤ 35/(2*eta)*B^2*band g t := by
  obtain ⟨_,hi,he⟩ := band_spectral h1 h2 t
  rw [(sphere_jump h1 h2 _).2,he,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ =>
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (sinc_le_one _))) (sq_nonneg _))
    (hi.const_mul _) ?_
  filter_upwards with ξ
  rw [← mul_assoc _ (M _) _, mul_assoc B t]
  exact mul_le_mul_of_nonneg_right (multiplier hB (by positivity)) (sq_nonneg _)

end YongLi
