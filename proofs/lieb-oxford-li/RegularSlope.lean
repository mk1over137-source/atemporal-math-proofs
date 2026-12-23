module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Correction

@[expose] public section

/-!
A uniform Lipschitz estimate for the regular part of the Neumann kernel.
The pointwise comparison keeps a factor of s, so dividing by s in the
integrand of the harmonic correction does not increase the Lipschitz bound.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Neumann

/-- A common Lipschitz bound, for all sources of norm at most b. -/
noncomputable def regSlope (B b : ℝ) : ℝ := 2 * b / (B * (B-b)^2)

theorem regSlope_nonneg {B b : ℝ} (hB : 0 < B) (hb0 : 0 ≤ b) :
    0 ≤ regSlope B b := by
  unfold regSlope
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B b s : ℝ} {x y c : E}

private noncomputable def regImage (B s : ℝ) (x c : E) : E :=
  (B / ‖c‖) • c - (s * ‖c‖ / B) • x

private theorem regImage_lower (hB : 0 < B) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : ‖x‖ ≤ B) (hc : ‖c‖ ≤ b) (hc0 : 0 < ‖c‖) :
    B - b ≤ ‖regImage B s x c‖ := by
  have hs0 := hs.1
  have hsmul : ‖(s * ‖c‖ / B) • x‖ ≤ b := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ s * ‖c‖ / B * B := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = s * ‖c‖ := div_mul_cancel₀ _ hB.ne'
      _ ≤ ‖c‖ := mul_le_of_le_one_left hc0.le hs.2
      _ ≤ b := hc
  unfold regImage
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hc0.ne']
  exact sub_le_sub_left hsmul _

private theorem regProfile_image (hB : 0 < B) (hs : 0 ≤ s) (hc0 : 0 < ‖c‖) :
    regProfile (⟪x,c⟫_ℝ / B^2) (‖x‖ * ‖c‖ / B^2) s = B / ‖regImage B s x c‖ := by
  have h : 1 - 2*s*(⟪x,c⟫_ℝ / B^2) + (s * (‖x‖*‖c‖ / B^2))^2 =
      ‖regImage B s x c‖^2 / B^2 := by
    unfold regImage
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm c x,
      norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    field_simp
  unfold regProfile
  rw [h, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hB.le,
    div_div_eq_mul_div, one_mul]

theorem regProfile_lipschitz (hB : 0 < B) (hb : b < B)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hc : ‖c‖ ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) :
    |regProfile (⟪x,c⟫_ℝ / B^2) (‖x‖ * ‖c‖ / B^2) s -
      regProfile (⟪y,c⟫_ℝ / B^2) (‖y‖ * ‖c‖ / B^2) s| ≤
      s * (b / (B-b)^2 * ‖x-y‖) := by
  have hb0 := (norm_nonneg _).trans hc
  have hs0 := hs.1
  have hgap := sub_pos.mpr hb
  by_cases h : c = 0
  · subst c
    simp only [inner_zero_right, norm_zero, mul_zero, sub_self, abs_zero]
    positivity
  have hc0 := norm_pos_iff.mpr h
  rw [regProfile_image hB hs0 hc0, regProfile_image hB hs0 hc0]
  have hX := regImage_lower hB hs hx hc hc0
  have hY := regImage_lower hB hs hy hc hc0
  have hnorm : |‖regImage B s y c‖ - ‖regImage B s x c‖| ≤ s*b/B * ‖x-y‖ := by
    apply le_trans (abs_norm_sub_norm_le _ _)
    unfold regImage
    rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hs0) hB.le) (norm_nonneg _)
  calc
    _ = B * |‖regImage B s y c‖ - ‖regImage B s x c‖| /
        (‖regImage B s x c‖ * ‖regImage B s y c‖) := by
      rw [div_sub_div B B (hgap.trans_le hX).ne' (hgap.trans_le hY).ne',
        mul_comm ‖regImage B s x c‖ B,
        ← mul_sub, abs_div,
        abs_mul, abs_of_pos hB, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ B * (s*b/B * ‖x-y‖) / (B-b)^2 := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm hB.le) (by positivity)
      rw [sq]
      exact mul_le_mul hX hY hgap.le (norm_nonneg _)
    _ = _ := by field_simp

private theorem regQuotient_integrable_ball (hB : 0 < B) (hb : b < B)
    (hx : ‖x‖ ≤ B) (hc : ‖c‖ ≤ b) :
    IntervalIntegrable (regQuotient (⟪x,c⟫_ℝ / B^2) (‖x‖ * ‖c‖ / B^2)) volume 0 1 := by
  apply regQuotient_integrable (θ := B*b/B^2)
  · rw [abs_div, abs_of_nonneg (sq_nonneg B)]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm x c) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul hx hc (norm_nonneg _) hB.le) (sq_nonneg _)
  · rw [div_lt_one (by positivity), sq]
    exact mul_lt_mul_of_pos_left hb hB


/-- Lipschitz estimate on the entire closed control ball. -/
theorem regKernel_lipschitz (hB : 0 < B) (hb : b < B)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hc : ‖c‖ ≤ b) :
    |regKernel B x c - regKernel B y c| ≤ regSlope B b * ‖x-y‖ := by
  have hxI := regQuotient_integrable_ball hB hb hx hc
  have hyI := regQuotient_integrable_ball hB hb hy hc
  let K := b / (B-b)^2 * ‖x-y‖
  have hq : ∀ s ∈ uIoc (0:ℝ) 1,
      ‖regQuotient (⟪x,c⟫_ℝ / B^2) (‖x‖ * ‖c‖ / B^2) s -
       regQuotient (⟪y,c⟫_ℝ / B^2) (‖y‖ * ‖c‖ / B^2) s‖ ≤ K := by
    rw [uIoc_of_le zero_le_one]
    intro s hs
    unfold regQuotient
    rw [Real.norm_eq_abs, div_sub_div_same, sub_sub_sub_cancel_right, abs_div, abs_of_pos hs.1,
      div_le_iff₀ hs.1, mul_comm K]
    exact regProfile_lipschitz hB hb hx hy hc (Ioc_subset_Icc_self hs)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hq
  rw [intervalIntegral.integral_sub hxI hyI, Real.norm_eq_abs,
    sub_zero, abs_one, mul_one] at hi
  have hp := regProfile_lipschitz hB hb hx hy hc (right_mem_Icc.mpr zero_le_one)
  rw [one_mul] at hp
  unfold regKernel regValue
  rw [div_sub_div_same, add_sub_add_comm, sub_sub_sub_cancel_right, abs_div, abs_of_pos hB]
  apply le_trans (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hp hi)) hB.le)
  unfold K regSlope
  have hgap := sub_pos.mpr hb
  exact le_of_eq (by field_simp; ring)

end Neumann
