module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §5. Proofs assisted by OpenAI Codex.
public import LiCosine
public import LiSynthesis

@[expose] public section

/-!
# First moments of tangent balls and shells

Use the distribution of a direction cosine in three dimensions to evaluate both
moments. The resulting bounds apply in every unit direction.
-/

open MeasureTheory Set Metric Filter
open scoped Topology Gradient ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
open LiebOxford.BlueprintVerify.ObstacleLift
open Neumann.YongLi.Overlap
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space
local notation "S₂" => Metric.sphere (0:R3) 1
local notation "Q" => Neumann.YongLi.Overlap.tangent
variable {N : ℕ} {h : R3 → ℝ} {cap decay s t : ℝ} {ω : R3}

/-- A weighted sphere integral in the moving tangent ball formula. -/
theorem polar_shell (hω : ‖ω‖ = 1) (ht : 0 < t) :
    shell ω (fun x => ‖x‖) t = (8/5)*t := by
  let g := fun r : ℝ => (t/2)*r^3
  have he (n : S₂) : ‖t • ω + t • n.val‖ * (1 + inner ℝ n.val ω) =
      g ‖-ω - (1:ℝ) • n.val‖ := by
    have hn : ‖n.val‖ = 1 := norm_eq_of_mem_sphere n
    have h1 : ‖ω+n.val‖^2 = 2*(1+inner ℝ n.val ω) := by
      rw [norm_add_sq_real,hω,hn,real_inner_comm]; ring
    rw [← smul_add, norm_smul,Real.norm_of_nonneg ht.le,one_smul,
      show -ω - n.val = -(ω+n.val) by abel,norm_neg]
    unfold g
    rw [pow_succ, h1]
    ring
  unfold shell
  simp_rw [he]
  have hm : ‖-ω‖ = 1 := by rw [norm_neg,hω]
  rw [spherical_slice_integral (φ:=g) (by unfold g;fun_prop)
    (norm_pos_iff.mp (by rw [hm];norm_num)) one_pos,hm]
  simp_rw [show ∀ x : ℝ, x*g x = (t/2)*x^4 by intro x; unfold g; ring]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Translate a normalized ball integral to a Lebesgue integral over a ball centered at the
origin. -/
theorem shift_ball (f : R3 → ℝ) (x : R3) (t : ℝ) :
    (∫ y in ball x t, f y ∂ν) = c^3 * ∫ u in ball (0:R3) t, f (x+u) := by
  rw [← integral_indicator measurableSet_ball, Z.raw_integral,smul_eq_mul,
    ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self ((ball x t).indicator f) x]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he : (x+y ∈ ball x t) ↔ (y ∈ ball (0:R3) t) := by
    simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
  dsimp only
  by_cases hy : y ∈ ball (0:R3) t
  · rw [indicator_of_mem hy,indicator_of_mem (he.mpr hy)]
  · rw [indicator_of_notMem hy,indicator_of_notMem (he.not.mpr hy)]

/-- Compute the spherical mean distance from the origin on a shell centered at `t • ω`,
including the factor `r^2`. -/
theorem polar_slice (hω : ‖ω‖ = 1) (ht : 0 < t)
    {r : ℝ} (hr : r ∈ Icc 0 t) :
    r^2 * (∫ n : S₂, ‖t • ω + r • n.val‖ ∂unitSphereMeasure) =
      t * r^2 + (1/(3*t)) * r^4 := by
  rcases hr.1.eq_or_lt with rfl|h
  · simp
  have hm : ‖-(t • ω)‖ = t := by rw [norm_neg,norm_smul,Real.norm_of_nonneg ht.le,hω,mul_one]
  have he (n : S₂) : ‖t • ω + r • n.val‖ = ‖-(t • ω) - r • n.val‖ := by
    rw [show -(t • ω) - r • n.val = -(t • ω + r • n.val) by abel,norm_neg]
  simp_rw [he]
  rw [spherical_slice_integral (φ:=fun u => u) continuous_id (norm_pos_iff.mp (show 0 < ‖-(t • ω)‖ by rw [hm];exact ht)) h,
    hm, abs_of_nonpos (sub_nonpos.mpr hr.2)]
  simp_rw [← sq]
  rw [integral_pow]
  field_simp
  ring

/-- The first radial moment of a tangent ball of radius `t` is `6/5*t^4` in normalized volume. -/
theorem polar_ball (hω : ‖ω‖ = 1) (ht : 0 < t) :
    Q ω (fun x => ‖x‖) t = 6/5*t^4 := by
  rw [tangent_eq, shift_ball, integral_ball_polar_R3 ht.le
    (integrableOn_ball_of_continuous (by fun_prop) 0 t)]
  have h1 : IntervalIntegrable (fun r : ℝ => t*r^2) volume 0 t :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => 1/(3*t)*r^4) volume 0 t :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have he : (∫ r in (0:ℝ)..t, r^2 *
      (∫ n : S₂, ‖t • ω + r • n.val‖ ∂unitSphereMeasure)) =
      ∫ r in (0:ℝ)..t, t*r^2 + (1/(3*t))*r^4 := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht.le]
    exact fun _ hr => polar_slice hω ht hr
  rw [he, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,c_cubed]
  norm_num
  field_simp [Real.pi_ne_zero]
  ring

/-- The exact ball and shell integrals imply both moment bounds for each unit direction. -/
theorem polar_moments (hω : ‖ω‖ = 1) : Moments ω where
  ball_le _ ht := (polar_ball hω ht.1).le
  shell_le t ht := by rw [polar_shell hω ht.1]; linarith only [ht.2]

end YongLi
