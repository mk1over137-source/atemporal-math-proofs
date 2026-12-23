module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

/-!
Bounds on the regular part of the Neumann kernel in a ball. The scalar
parameters are `a = ⟪x,c⟫/B²` and `r = ‖x‖ ‖c‖/B²`. The contribution of the
integral is kept logarithmic until the last corollary.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Neumann

/-- Generating function along the segment from zero to the source. -/
noncomputable def regProfile (a r s : ℝ) : ℝ :=
  1 / Real.sqrt (1 - 2*s*a + (s*r)^2)

/-- The value at zero of the quotient is irrelevant to the integral. -/
noncomputable def regQuotient (a r s : ℝ) : ℝ :=
  (regProfile a r s - 1) / s

/-- The scaled harmonic correction. -/
noncomputable def regValue (B a r : ℝ) : ℝ :=
  (regProfile a r 1 - 1 + ∫ s in (0:ℝ)..1, regQuotient a r s) / B

private theorem regDen_pos {t s : ℝ} (ht : t < 1) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < 1 - s*t := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · simp [← h]
  · linarith [mul_pos h (sub_pos.mpr ht), hs.2]

theorem regProfile_bounds {a r θ s : ℝ} (ha : |a| ≤ r) (hr : r ≤ θ)
    (hθ : θ < 1) (hs : s ∈ Icc (0:ℝ) 1) :
    1 / (1 - s*(-θ)) ≤ regProfile a r s ∧ regProfile a r s ≤ 1 / (1 - s*θ) := by
  have hr0 := (abs_nonneg _).trans ha
  have h₂ := mul_le_mul_of_nonneg_left hr hs.1
  have h₃ : 1 - s*θ ≤ Real.sqrt (1 - 2*s*a + (s*r)^2) := by
    apply le_trans (show 1 - s*θ ≤ 1 - s*r by linarith)
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hs.1]
  have h₄ : Real.sqrt (1 - 2*s*a + (s*r)^2) ≤ 1 - s*(-θ) := by
    apply le_trans _ (show 1 + s*r ≤ 1 - s*(-θ) by linarith)
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith [mul_nonneg hs.1 hr0]
    · nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hs.1]
  exact ⟨one_div_le_one_div_of_le ((regDen_pos hθ hs).trans_le h₃) h₄,
    one_div_le_one_div_of_le (regDen_pos hθ hs) h₃⟩

private theorem reg_algebra {t s : ℝ} (ht : t < 1) (hs : s ∈ Ioc (0:ℝ) 1) :
    (1 / (1 - s*t) - 1) / s = t / (1 - s*t) := by
  have h := regDen_pos ht (Ioc_subset_Icc_self hs)
  have hs0 := hs.1
  field_simp
  ring

theorem regQuotient_bounds {a r θ s : ℝ} (ha : |a| ≤ r) (hr : r ≤ θ)
    (hθ : θ < 1) (hs : s ∈ Ioc (0:ℝ) 1) :
    -θ / (1 - s*(-θ)) ≤ regQuotient a r s ∧ regQuotient a r s ≤ θ / (1 - s*θ) := by
  have hθ0 := ((abs_nonneg _).trans ha).trans hr
  have h := regProfile_bounds ha hr hθ (Ioc_subset_Icc_self hs)
  rw [← reg_algebra (t := -θ) (by linarith) hs, ← reg_algebra hθ hs]
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub h.1 (le_refl 1)) hs.1.le,
    div_le_div_of_nonneg_right (sub_le_sub h.2 (le_refl 1)) hs.1.le⟩

private theorem reg_cmp_int {t : ℝ} (ht : t < 1) :
    IntervalIntegrable (fun s => t / (1 - s*t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_const.div (by fun_prop) fun s hs => (regDen_pos ht hs).ne'

private theorem reg_cmp_eq {t : ℝ} (ht : t < 1) :
    ∫ s in (0:ℝ)..1, t / (1 - s*t) = -Real.log (1-t) := by
  have hd : ∀ s ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun x => -Real.log (1 - x*t)) (t / (1 - s*t)) s := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have h : HasDerivAt (fun x => 1 - x*t) (-t) s := by
      simpa using ((hasDerivAt_id' s).mul_const t).const_sub 1
    simpa only [neg_div, neg_neg] using! (h.log (regDen_pos ht hs).ne').neg
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (reg_cmp_int ht)

theorem regQuotient_integrable {a r θ : ℝ} (ha : |a| ≤ r) (hr : r ≤ θ) (hθ : θ < 1) :
    IntervalIntegrable (regQuotient a r) volume 0 1 := by
  have hθ0 := ((abs_nonneg _).trans ha).trans hr
  have hneg : -θ < 1 := by linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((reg_cmp_int hθ).sub (reg_cmp_int hneg))
  refine Integrable.mono' h ?_ ?_
  · have hm : Measurable (regQuotient a r) := by
      unfold regQuotient regProfile
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h₁ := regQuotient_bounds ha hr hθ hs
    have hp := div_nonneg hθ0 (regDen_pos hθ (Ioc_subset_Icc_self hs)).le
    have hn := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ0)
      (regDen_pos hneg (Ioc_subset_Icc_self hs)).le
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h₁.1, h₁.2]


/-- Value on a collinear pair with signed dot product t. -/
noncomputable def regEdge (B t : ℝ) : ℝ :=
  (t / (1-t) - Real.log (1-t)) / B

theorem regValue_bounds {B a r θ : ℝ} (hB : 0 < B)
    (ha : |a| ≤ r) (hr : r ≤ θ) (hθ : θ < 1) :
    regEdge B (-θ) ≤ regValue B a r ∧ regValue B a r ≤ regEdge B θ := by
  have hθ0 := ((abs_nonneg _).trans ha).trans hr
  have hn : -θ < 1 := by linarith
  have hQ := regQuotient_integrable ha hr hθ
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (reg_cmp_int hn) hQ (fun _ hs => (regQuotient_bounds ha hr hθ (Ioo_subset_Ioc_self hs)).1)
  have hj := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    hQ (reg_cmp_int hθ) (fun _ hs => (regQuotient_bounds ha hr hθ (Ioo_subset_Ioc_self hs)).2)
  rw [reg_cmp_eq hn] at hi
  rw [reg_cmp_eq hθ] at hj
  have hp := regProfile_bounds ha hr hθ (right_mem_Icc.mpr zero_le_one)
  have hlin (t : ℝ) (ht : t < 1) : 1 / (1 - 1*t) = 1 + t / (1-t) := by
    have h := sub_pos.mpr ht
    rw [one_mul]
    field_simp
    ring
  rw [hlin _ hn, hlin _ hθ] at hp
  unfold regEdge regValue
  constructor <;> apply div_le_div_of_nonneg_right _ hB.le <;> linarith [hp.1, hp.2]

/-- Potential evaluated at x with source at c and control radius B. -/
noncomputable def regKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : ℝ) (x c : E) : ℝ :=
  regValue B (⟪x, c⟫_ℝ / B^2) (‖x‖ * ‖c‖ / B^2)

theorem regKernel_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B b : ℝ} {x c : E} (hB : 0 < B) (hb : b < B) (hx : ‖x‖ ≤ b) (hc : ‖c‖ ≤ b) :
    regEdge B (-(b^2 / B^2)) ≤ regKernel B x c ∧ regKernel B x c ≤ regEdge B (b^2 / B^2) := by
  have hb0 := (norm_nonneg _).trans hx
  apply regValue_bounds hB
  · rw [abs_div, abs_of_nonneg (sq_nonneg B)]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm x c) (sq_nonneg _)
  · rw [sq b]
    exact div_le_div_of_nonneg_right (mul_le_mul hx hc (norm_nonneg _) hb0) (sq_nonneg _)
  · rw [div_lt_one (by positivity)]
    nlinarith

/-- Exact upper bound on Hᵥ(v) - Hᵥ(w) - H𝓌(v) + H𝓌(w) over the inner ball. -/
noncomputable def correctionCost (B θ : ℝ) : ℝ :=
  (2 / B) * (θ / (1-θ) + θ / (1+θ) + Real.log (1+θ) - Real.log (1-θ))

theorem correctionCost_eq (B θ : ℝ) :
    correctionCost B θ = 2 * (regEdge B θ - regEdge B (-θ)) := by
  unfold correctionCost regEdge
  rw [sub_neg_eq_add]
  ring

theorem pair_correction_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B b : ℝ} {v w : E} (hB : 0 < B) (hb : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) :
    regKernel B v v - regKernel B w v - regKernel B v w + regKernel B w w ≤
      correctionCost B (b^2 / B^2) := by
  rw [correctionCost_eq]
  linarith only [(regKernel_bounds hB hb hv hv).2, (regKernel_bounds hB hb hw hw).2,
    (regKernel_bounds hB hb hv hw).1, (regKernel_bounds hB hb hw hv).1]

theorem correctionCost_le {B θ : ℝ} (hB : 0 < B) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    correctionCost B θ ≤ 4*θ/B * (1/(1-θ) + 1) := by
  have hn := sub_pos.mpr hθ
  have hp : 0 < 1+θ := by positivity
  have h₁ : θ / (1+θ) ≤ θ := by
    rw [div_le_iff₀ hp]
    nlinarith
  have h₂ := Real.log_le_sub_one_of_pos hp
  have h₃ := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
  rw [Real.log_inv] at h₃
  have h₄ : (1-θ)⁻¹ - 1 = θ/(1-θ) := by field_simp; ring
  rw [h₄] at h₃
  unfold correctionCost
  calc
    _ ≤ 2 / B * (2*(θ/(1-θ) + θ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring


/-- Exact evaluation when the two arguments are collinear. -/
theorem regValue_edge {B t r : ℝ} (ht : t < 1) (hr : r^2 = t^2) :
    regValue B t r = regEdge B t := by
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      regProfile t r s = 1 / (1 - s*t) := by
    unfold regProfile
    rw [show 1 - 2*s*t + (s*r)^2 = (1 - s*t)^2 by rw [mul_pow, hr]; ring,
      Real.sqrt_sq (regDen_pos ht hs).le]
  have hq : ∫ s in (0:ℝ)..1, regQuotient t r s = -Real.log (1-t) := by
    rw [← reg_cmp_eq ht]
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le zero_le_one]
    apply Filter.Eventually.of_forall
    intro s hs
    unfold regQuotient
    rw [hp s (Ioc_subset_Icc_self hs), reg_algebra ht hs]
  unfold regValue regEdge
  rw [hq, hp 1 (right_mem_Icc.mpr zero_le_one), one_mul]
  have ht' := sub_pos.mpr ht
  congr 1
  field_simp
  ring

/-- Antipodal points of norm b attain the bound, so the uniform constant for
this correction alone is optimal. -/
theorem pair_correction_antipodal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B b : ℝ} {v : E} (hB : 0 < B) (hb : b < B) (hv : ‖v‖ = b) :
    regKernel B v v - regKernel B (-v) v - regKernel B v (-v) + regKernel B (-v) (-v) =
      correctionCost B (b^2 / B^2) := by
  have hb0 := (norm_nonneg _).trans hv.le
  have hθ : b^2/B^2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hn : -(b^2/B^2) < 1 := by
    linarith [show 0 ≤ b^2/B^2 by positivity]
  rw [correctionCost_eq]
  simp only [regKernel, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq, norm_neg, hv, neg_div, ← sq]
  rw [regValue_edge hθ rfl, regValue_edge hn (by ring)]
  ring

theorem correctionCost_nonneg {B θ : ℝ} (hB : 0 < B) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    0 ≤ correctionCost B θ := by
  have hn := sub_pos.mpr hθ
  have hp := Real.log_nonneg (show 1 ≤ 1+θ by linarith)
  have hq := Real.log_nonpos hn.le (show 1-θ ≤ 1 by linarith)
  unfold correctionCost
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr (hq.trans (by positivity))

theorem correctionCost_lt {B θ : ℝ} (hB : 0 < B) (hθ0 : 0 < θ) (hθ : θ < 1) :
    correctionCost B θ < 4*θ/B * (1/(1-θ) + 1) := by
  have hn := sub_pos.mpr hθ
  have hp : 0 < 1+θ := by positivity
  have h₁ : θ / (1+θ) < θ := by
    rw [div_lt_iff₀ hp]
    nlinarith
  have h₂ := Real.log_le_sub_one_of_pos hp
  have h₃ := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
  rw [Real.log_inv] at h₃
  have h₄ : (1-θ)⁻¹ - 1 = θ/(1-θ) := by field_simp; ring
  rw [h₄] at h₃
  unfold correctionCost
  calc
    _ < 2 / B * (2*(θ/(1-θ) + θ)) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith
    _ = _ := by ring

end Neumann
