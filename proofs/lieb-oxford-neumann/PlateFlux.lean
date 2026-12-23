module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeakMinBase
public import PlateGrowth

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

/-- Upper tangent bound, by convexity of the complementary penalty. -/
theorem plateH_remainder (p q : ℝ) :
    plateH p - plateH q ≤ plateSlope q * (p-q) + (p-q)^2 / 2 := by
  let J : ℝ → ℝ := fun z => z^2/2 - plateH z
  have hd (z : ℝ) : HasDerivAt J (z - plateSlope z) z := by
    convert! (((hasDerivAt_id' z).pow 2).div_const 2).sub (plateH_hasDerivAt z) using 1
    norm_num
  have hd' : deriv J = fun z => z - plateSlope z := funext fun z => (hd z).deriv
  have hd2 (z : ℝ) : HasDerivAt (deriv J) (1 - expNegInvGlue (z-1)) z := by
    rw [hd']
    exact (hasDerivAt_id' z).sub (plateSlope_hasDerivAt z)
  have hJ : Differentiable ℝ J := fun z => (hd z).differentiableAt
  have hc : ConvexOn ℝ univ J := by
    apply convexOn_of_deriv2_nonneg convex_univ hJ.continuous.continuousOn hJ.differentiableOn
    · exact (show Differentiable ℝ (deriv J) from
        fun z => (hd2 z).differentiableAt).differentiableOn
    · intro z _
      change 0 ≤ deriv (deriv J) z
      rw [(hd2 z).deriv]
      exact sub_nonneg.mpr (by simpa only [plateH_second] using (plateH_second_bounds z).2)
  have h : (p-q)*(q-plateSlope q) ≤ J p - J q := by
    rcases lt_trichotomy q p with h|h|h
    · have hi := hc.le_slope_of_hasDerivWithinAt (mem_univ q) (mem_univ p) h
        (hd q).hasDerivWithinAt
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h),mul_comm] at hi
      exact hi
    · simp [h]
    · have hi := hc.slope_le_of_hasDerivWithinAt (mem_univ p) (mem_univ q) h
        (hd q).hasDerivWithinAt
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hi
      linarith
  unfold J at h
  linarith

/-- Radial flux of the penalized integrand at the gradient vector p. -/
def plateFlux (n : ℕ) (p : V) : V :=
  (1 + (n+1:ℝ)*plateSlope ‖p‖ / ‖p‖) • p

private theorem slope_ratio (q : ℝ) (hq : 0 ≤ q) :
    plateSlope q / q ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (plateSlope_nonneg q) hq,?_⟩
  rcases hq.eq_or_lt with h|h
  · simp [← h]
  exact (div_le_one h).mpr (plateSlope_le h.le)

theorem plateFlux_norm (n : ℕ) (p : V) : ‖plateFlux n p‖ ≤ (n+2:ℝ) * ‖p‖ := by
  have h := slope_ratio ‖p‖ (norm_nonneg _)
  rw [plateFlux,norm_smul,mul_div_assoc,Real.norm_of_nonneg
    (add_nonneg zero_le_one (mul_nonneg (by positivity) h.1))]
  exact mul_le_mul_of_nonneg_right (by nlinarith [h.2]) (norm_nonneg _)

/-- Quantitative differentiability, including at a zero gradient. -/
theorem plateFlux_taylor (n : ℕ) (p q : V) :
    let R := plateLaw n ‖p‖ - plateLaw n ‖q‖ - ⟪plateFlux n q,p-q⟫_ℝ
    ‖p-q‖^2/2 ≤ R ∧ R ≤ ((n:ℝ)+2)/2 * ‖p-q‖^2 := by
  have h := slope_ratio ‖q‖ (norm_nonneg _)
  have hh : ⟪p,q⟫_ℝ ≤ ‖p‖*‖q‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm p q)
  have hs : plateSlope ‖q‖ / ‖q‖ * ‖q‖ = plateSlope ‖q‖ := by
    rcases (norm_nonneg q).eq_or_lt with hq|hq
    · simp [← hq,plateSlope_zero zero_le_one]
    exact div_mul_cancel₀ _ hq.ne'
  let a := plateSlope ‖q‖/‖q‖
  have he : a * (‖p‖ * ‖q‖ - ‖q‖^2) = (‖p‖-‖q‖)*plateSlope ‖q‖ := by
    rw [show plateSlope ‖q‖ = a * ‖q‖ from hs.symm]
    ring
  have hl : 0 ≤ plateH ‖p‖ - plateH ‖q‖ - a*(⟪p,q⟫_ℝ-‖q‖^2) := by
    have hb : 0 ≤ a*(‖p‖*‖q‖ - ⟪p,q⟫_ℝ) := mul_nonneg h.1 (sub_nonneg.mpr hh)
    linarith only [he,hb,plateH_tangent ‖p‖ ‖q‖]
  have hu : plateH ‖p‖ - plateH ‖q‖ - a*(⟪p,q⟫_ℝ-‖q‖^2) ≤ ‖p-q‖^2/2 := by
    have hb : a * (‖p‖*‖q‖ - ⟪p,q⟫_ℝ) ≤ 1 * (‖p‖*‖q‖ - ⟪p,q⟫_ℝ) :=
      mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr hh)
    rw [norm_sub_sq_real]
    linarith only [he,hb,plateH_remainder ‖p‖ ‖q‖]
  dsimp only
  rw [plateFlux,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm p q,mul_div_assoc]
  unfold plateLaw
  unfold a at hl hu
  constructor
  · linarith only [norm_sub_sq_real p q,mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) hl]
  · linarith only [norm_sub_sq_real p q,mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ n+1 by positivity)]

end Neumann
