module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierBall

@[expose] public section

/-! Li's scalar Fourier-multiplier estimate. The proof clips z at 27/10
before integrating a pointwise quartic inequality for the ball transform.
This is independent of the Plancherel step and its changes of variables. -/
open Real Set MeasureTheory
noncomputable section
namespace YongLi

/-- Average of the loss in the squared ball transform against the charge weight. -/
def M (z : ℝ) := 1/2 * ∫ a in Ioo (0:ℝ) (4/7), (1-a^4)*(1-W (a*z)^2)

private def primitive (p a : ℝ) :=
  (a^3/3-a^7/7)*p^2/5 - (a^5/5-a^9/9)*(3/175)*p^4

private theorem mult_primitive (p a : ℝ) : HasDerivAt (primitive p)
    ((1-a^4)*((a*p)^2/5 - 3/175*(a*p)^4)) a := by
  have h1 := (((hasDerivAt_pow 3 a).div_const 3).sub ((hasDerivAt_pow 7 a).div_const 7))
  have h2 := (((hasDerivAt_pow 5 a).div_const 5).sub ((hasDerivAt_pow 9 a).div_const 9))
  unfold primitive
  apply ((((h1.mul_const (p^2)).div_const 5)).sub ((h2.mul_const (3/175)).mul_const
    (p^4))).congr_deriv
  norm_num
  ring

/-- A clipped frequency gives a quartic lower estimate for the multiplier. -/
theorem M_lower {p z : ℝ} (hp : 0 ≤ p) (hpz : p ≤ z) (hu : p ≤ 27/10) :
    2*eta/105 * p^2 * (1-p^2/25) ≤ M z := by
  have ha : (0:ℝ) ≤ 4/7 := by norm_num
  have hc : Continuous (fun a : ℝ => (1-a^4)*((a*p)^2/5 - 3/175*(a*p)^4)) := by fun_prop
  have hd : Continuous (fun a : ℝ => (1-a^4)*(1-W (a*z)^2)) := by
    have := W_continuous
    fun_prop
  have hf : (∫ a in (0:ℝ)..4/7, (1-a^4)*((a*p)^2/5 - 3/175*(a*p)^4)) =
      primitive p (4/7) - primitive p 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => mult_primitive p a)
      (hc.intervalIntegrable _ _)
  rw [M, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha]
  refine le_trans (b := 1/2 * (primitive p (4/7) - primitive p 0)) ?_ ?_
  · unfold primitive eta
    linarith only [show 0 ≤ p^4 by positivity]
  rw [← hf]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ha
    (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _) ?_) (by norm_num)
  rintro a ⟨ha0,ha1⟩
  have h4 : a^4 ≤ 1 := pow_le_one₀ ha0 (by linarith)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h4)
  exact W_sq (mul_nonneg ha0 hp) (mul_le_mul_of_nonneg_left hpz ha0)
    (by linarith only [mul_le_mul ha1 hu hp ha])

/-- The lower estimate at zero gives nonnegativity for all nonnegative frequencies. -/
theorem M_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ M z := by
  simpa using M_lower le_rfl hz (by norm_num)

/-- Rescale the quartic comparison by the squared displacement parameter. -/
theorem M_scaled {p z : ℝ} (hp : 0 ≤ p) (hpz : p ≤ z) (hu : p ≤ 27/10) (B : ℝ) :
    (B*p)^2 * (1-p^2/25) / 3 ≤ 35/(2*eta)*B^2*M z := by
  have he : 0 < eta := by norm_num [eta]
  apply le_trans _ (mul_le_mul_of_nonneg_left (M_lower hp hpz hu)
    (show 0 ≤ 35/(2*eta)*B^2 by positivity))
  apply le_of_eq
  field_simp
  ring

/-- Use the polynomial sinc estimate below the scaled frequency threshold. -/
theorem multiplier_small {B z : ℝ} (hB : 5/4 ≤ B) (hz : 0 ≤ z) (hv : B*z ≤ 27/8) :
    2*(1-Real.sinc (B*z)) ≤ 35/(2*eta)*B^2*M z := by
  have hb : 0 ≤ B := by linarith
  have h0 := mul_nonneg hb hz
  have hz' : z ≤ 27/10 := by linarith [mul_le_mul_of_nonneg_right hB hz]
  refine (sinc_series h0).trans (le_trans ?_ (M_scaled hz le_rfl hz' B))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right hB hz
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hv 2) (sq_nonneg (B*z))
  linarith only [h2,h3,sq_nonneg z]

/-- Compare the large-frequency sinc bound with the clipped multiplier above the threshold. -/
theorem multiplier_large {B z : ℝ} (hB : 5/4 ≤ B) (hz : 0 ≤ z) (hv : 27/8 ≤ B*z) :
    2*(1-Real.sinc (B*z)) ≤ 35/(2*eta)*B^2*M z := by
  let p : ℝ := min z (27/10)
  have hp : 0 ≤ p := le_min hz (by norm_num)
  have hu : p ≤ 27/10 := min_le_right _ _
  have hbp : 27/8 ≤ B*p := by
    unfold p
    rcases le_total z (27/10) with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    linarith
  refine (sinc_large (by linarith : 3 ≤ B*z)).trans
    (le_trans ?_ (M_scaled hp (min_le_left _ _) hu B))
  have h1 := pow_le_pow_left₀ (by norm_num) hbp 2
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) (sq_nonneg (B*p))
  linarith only [h1,h2]

/-- Two directed bounds, §3, equation (8), scalar multiplier estimate. -/
theorem multiplier {B z : ℝ} (hB : 5/4 ≤ B) (hz : 0 ≤ z) :
    2*(1-Real.sinc (B*z)) ≤ 35/(2*eta)*B^2*M z := by
  exact (le_total (B*z) (27/8)).elim (multiplier_small hB hz) (multiplier_large hB hz)

end YongLi
