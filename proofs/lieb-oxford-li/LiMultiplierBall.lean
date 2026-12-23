module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierTaylor

@[expose] public section

/-! A quartic majorant for the ball transform. Evaluating that
majorant at a smaller argument is sufficient even past the first
zero of the ball transform. -/
open Real Set MeasureTheory
noncomputable section
namespace YongLi

/-- Fourier multiplier of probability volume on the unit ball. -/
def W (t : ℝ) := if t = 0 then 1 else 3*(sin t - t*cos t)/t^3

/-- Quartic upper approximation to the normalized ball transform. -/
def multP (t : ℝ) := 1 - t^2/10 + t^4/280

/-- Normalize the transform to one at zero frequency. -/
theorem W_zero : W 0 = 1 := by simp [W]

/-- The transform is even, so the nonnegative frequency estimates suffice. -/
theorem W_abs (t : ℝ) : W |t| = W t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  by_cases ht : t = 0
  · simp [ht]
  simp only [W, ite_eq_right ht, ite_eq_right (neg_ne_zero.mpr ht), sin_neg, cos_neg]
  ring

/-- A quadratic lower bound for the transform at nonnegative frequencies. -/
theorem W_lower {x : ℝ} (hx : 0 ≤ x) : 1 - x^2/10 ≤ W x := by
  rcases hx.eq_or_lt with rfl|hp
  · norm_num [W_zero]
  have hd (y : ℝ) : HasDerivAt
      (fun t : ℝ => 3*(sin t - t*cos t) - (t^3 - t^5/10))
      (3*y*(sin y - (y - y^3/6))) y := by
    apply ((((Real.hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul
      (Real.hasDerivAt_cos y))).const_mul 3).sub ((hasDerivAt_pow 3 y).sub
      ((hasDerivAt_pow 5 y).div_const 10))).congr_deriv
    norm_num
    ring
  have h := mult_nondecreasing hd (fun y hy => mul_nonneg (by positivity)
    (sub_nonneg.mpr (sin_ge_sub_cube hy))) hx
  norm_num at h
  rw [W, ite_eq_right hp.ne', le_div_iff₀ (pow_pos hp 3)]
  linarith only [h]

/-- The quartic polynomial bounds the transform from above on the positive half-line. -/
theorem W_upper {x : ℝ} (hx : 0 ≤ x) : W x ≤ multP x := by
  rcases hx.eq_or_lt with rfl|hp
  · norm_num [W_zero,multP]
  have hd (y : ℝ) : HasDerivAt
      (fun t : ℝ => t^3 - t^5/10 + t^7/280 - 3*(sin t - t*cos t))
      (3*y*(y - y^3/6 + y^5/120 - sin y)) y := by
    apply ((((hasDerivAt_pow 3 y).sub ((hasDerivAt_pow 5 y).div_const 10)).add
      ((hasDerivAt_pow 7 y).div_const 280)).sub (((Real.hasDerivAt_sin y).sub
      ((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y))).const_mul 3)).congr_deriv
    norm_num
    ring
  have h := mult_nondecreasing hd (fun y hy => mul_nonneg (by positivity)
    (sub_nonneg.mpr (sin_quintic hy))) hx
  norm_num at h
  rw [W, ite_eq_right hp.ne', div_le_iff₀ (pow_pos hp 3),multP]
  linarith only [h]

/-- At frequencies at least three, the absolute transform is bounded by four ninths. -/
theorem W_far {t : ℝ} (ht : 3 ≤ t) : |W t| ≤ 4/9 := by
  have hp : 0 < t := by linarith
  rw [W, ite_eq_right hp.ne', abs_div, abs_of_pos (pow_pos hp 3), div_le_iff₀ (pow_pos hp 3),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have h : |sin t - t*cos t| ≤ 1 + t := by
    refine (abs_sub _ _).trans (add_le_add (abs_sin_le_one _) ?_)
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (abs_cos_le_one _)
  have hh : 9*t ≤ t^3 := by nlinarith [mul_le_mul_of_nonneg_right (show 9 ≤ t^2 by nlinarith) hp.le]
  linarith only [h,hh,ht]

/-- Evaluate the quartic at a lower frequency up to two to bound the absolute transform. -/
theorem W_clip {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (hu : x ≤ 2) :
    |W t| ≤ multP x := by
  have ht : 0 ≤ t := hx.trans hxt
  have hx' : x^2 ≤ 4 := by nlinarith
  rcases le_total 3 t with h|h
  · refine (W_far h).trans ?_
    unfold multP
    linarith only [hx',show 0 ≤ x^4 by positivity]
  have ht' : t^2 ≤ 9 := by nlinarith
  rw [abs_of_nonneg (show 0 ≤ W t by linarith only [W_lower ht,ht'])]
  refine (W_upper ht).trans ?_
  unfold multP
  have hp := mul_nonneg (show 0 ≤ t^2 - x^2 by nlinarith)
    (show 0 ≤ 28 - x^2 - t^2 by linarith)
  linarith only [hp]

/-- The absolute normalized ball transform never exceeds one. -/
theorem W_bound (t : ℝ) : |W t| ≤ 1 := by
  rw [← W_abs]
  simpa [multP] using W_clip (x:=0) le_rfl (abs_nonneg t) (by norm_num)

/-- The normalization extends the transform continuously through zero. -/
theorem W_continuous : Continuous W := by
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  by_cases ht : t = 0
  · subst t
    rw [ContinuousAt,W_zero]
    have h : Continuous (fun y : ℝ => 1 - |y|^2/10) := by fun_prop
    have hm : Filter.Tendsto (fun y : ℝ => 1 - |y|^2/10) (nhds 0) (nhds 1) := by
      have hn := h.continuousAt (x:=0)
      unfold ContinuousAt at hn
      simpa using hn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hm tendsto_const_nhds
      (fun y => (W_lower (abs_nonneg y)).trans_eq (W_abs y))
      (fun y => (abs_le.mp (W_bound y)).2)
  · have hs : ContinuousAt (fun x : ℝ => 3*(sin x - x*cos x)/x^3) t := by fun_prop (disch := exact pow_ne_zero _ ht)
    apply hs.congr
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (show t ∈ ({0}:Set ℝ)ᶜ from ht)] with x hx
    simp only [W, ite_eq_right (show x ≠ 0 from hx)]

/-- Lower bound the loss in squared transform by a quartic evaluated at a clipped frequency. -/
theorem W_sq {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (hu : x ≤ 2) :
    x^2/5 - 3/175*x^4 ≤ 1-W t^2 := by
  have h := W_clip hx hxt hu
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,multP] at hs
  have ht := mul_nonneg (show 0 ≤ x^6 by positivity) (show 0 ≤ 56 - x^2 by nlinarith)
  linarith only [ht,hs]

end YongLi
