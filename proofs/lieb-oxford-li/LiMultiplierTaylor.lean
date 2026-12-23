module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiReduction

@[expose] public section

/-! Trigonometric inequalities from the derivative test. No series
truncation theorem, numerical approximations or floating-point bounds. -/
open Real Set MeasureTheory
noncomputable section
namespace YongLi

/-- Compare a function with its value at zero using a nonnegative derivative on the
nonnegative half-line. -/
theorem mult_nondecreasing {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).hasDerivWithinAt) (fun y hy => hg y (interior_subset hy))
  exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

/-- Quartic upper bound for cosine at nonnegative arguments. -/
theorem cos_quartic {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x^2/2 + x^4/24 := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => 1 - t^2/2 + t^4/24 - cos t)
      (sin y - (y - y^3/6)) y := by
    apply (((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)).congr_deriv
    norm_num
    ring
  have h := mult_nondecreasing hd (fun _ h => sub_nonneg.mpr (sin_ge_sub_cube h)) hx
  norm_num at h
  linarith only [h]

/-- Quintic upper bound for sine at nonnegative arguments. -/
theorem sin_quintic {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t - t^3/6 + t^5/120 - sin t)
      (1 - y^2/2 + y^4/24 - cos y) y := by
    apply ((((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y)).congr_deriv
    norm_num
    ring
  have h := mult_nondecreasing hd (fun _ h => sub_nonneg.mpr (cos_quartic h)) hx
  norm_num at h
  linarith only [h]

/-- Sixth-degree lower bound for cosine at nonnegative arguments. -/
theorem cos_sextic {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ cos x := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => cos t - (1 - t^2/2 + t^4/24 - t^6/720))
      (y - y^3/6 + y^5/120 - sin y) y := by
    apply ((Real.hasDerivAt_cos y).sub (((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720))).congr_deriv
    norm_num
    ring
  have h := mult_nondecreasing hd (fun _ h => sub_nonneg.mpr (sin_quintic h)) hx
  norm_num at h
  linarith only [h]

/-- Seventh-degree lower bound for sine at nonnegative arguments. -/
theorem sin_septic {x : ℝ} (hx : 0 ≤ x) :
    x - x^3/6 + x^5/120 - x^7/5040 ≤ sin x := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => sin t - (t - t^3/6 + t^5/120 - t^7/5040))
      (cos y - (1 - y^2/2 + y^4/24 - y^6/720)) y := by
    apply ((Real.hasDerivAt_sin y).sub ((((hasDerivAt_id' y).sub
      ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub
      ((hasDerivAt_pow 7 y).div_const 5040))).congr_deriv
    norm_num
    ring
  have h := mult_nondecreasing hd (fun _ h => sub_nonneg.mpr (cos_sextic h)) hx
  norm_num at h
  linarith only [h]

/-- Control twice the sinc deficit by a polynomial in the squared argument. -/
theorem sinc_series {v : ℝ} (hv : 0 ≤ v) :
    2*(1 - Real.sinc v) ≤ v^2 * (1 - v^2/20 + v^4/840) / 3 := by
  rcases hv.eq_or_lt with rfl|h
  · norm_num
  rw [Real.sinc_of_ne_zero h.ne']
  field_simp
  linarith only [sin_septic hv]

/-- Uniform bound for twice the sinc deficit beyond three. -/
theorem sinc_large {v : ℝ} (hv : 3 ≤ v) : 2*(1 - Real.sinc v) ≤ 8/3 := by
  have hp : 0 < v := by linarith
  rw [Real.sinc_of_ne_zero hp.ne']
  field_simp
  linarith only [hv,neg_one_le_sin v]

end YongLi
