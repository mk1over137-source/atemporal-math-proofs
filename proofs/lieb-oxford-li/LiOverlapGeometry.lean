module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import LiOverlap

@[expose] public section

/-! Scalar first moments and bisector geometry used in Li v1 §5.
The integral in the cosine variable uses normalized sphere measure.
The measure disintegration into this cosine variable is a separate step. -/
open MeasureTheory Set
noncomputable section
namespace Neumann.YongLi.Overlap
open Metric Filter
open scoped Topology
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.BlueprintVerify.ObstacleLift

/-- Beyond the bisector radius `β/ξ`, points on the scaled ray from `x` lie strictly closer to
`y`. -/
lemma bisector {x y ω : R3} {s β ξ t : ℝ}
    (hs : 0 < s) (hb : 0 < β) (hξ : 0 < ξ)
    (hd : ‖y-x‖ = 2*s*β)
    (hc : inner ℝ ω (y-x) = ‖y-x‖ * ξ) (ht : β/ξ < t) :
    ‖(x+(s*t) • ω)-y‖ < ‖(x+(s*t) • ω)-x‖ := by
  rw [show x+(s*t) • ω-y = (s*t) • ω - (y-x) by abel, add_sub_cancel_left,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, real_inner_smul_left, hc, hd]
  have h1 := (div_lt_iff₀ hξ).mp ht
  linarith only [mul_lt_mul_of_pos_left h1 (show 0 < 4*s^2*β by positivity)]

/-- Tangent balls along a unit direction are nested as the radius increases. -/
lemma tangent_nested {ω : R3} (hω : ‖ω‖ = 1) {r t : ℝ} (hrt : r ≤ t) :
    ball (r • ω) r ⊆ ball (t • ω) t := by
  intro x hx
  rw [mem_ball] at hx ⊢
  have h := dist_triangle x (r • ω) (t • ω)
  rw [dist_eq_norm (r • ω) (t • ω), ← sub_smul, norm_smul, hω, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hrt)] at h
  linarith

/-- In direction n a tangent ball of radius t extends to radius
2t (n·ω) when this is positive. The radial Jacobian is 3r². -/
lemma ball_moment_integral (t : ℝ) :
    (1/2:ℝ)*(∫ ξ in (0:ℝ)..1, ∫ r in (0:ℝ)..(2*t*ξ), 3*r^3) = 6/5*t^4 := by
  have h (x : ℝ) : (∫ r in (0:ℝ)..(2*t*x), 3*r^3) = (12*t^4)*x^4 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- With w = |ω+n|/2 one has dξ/2 = 2w dw and 1+ξ = 2w².
The magnitude of t(ω+n) is 2tw. -/
lemma shell_moment_integral (t : ℝ) :
    (∫ w in (0:ℝ)..1, (2*w)*(2*w^2)*(2*t*w)) = (8/5)*t := by
  simp_rw [show ∀ w : ℝ, (2*w)*(2*w^2)*(2*t*w) = (8*t)*w^4 by intro w; ring]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- The scalar shell moment is at most two for radii up to `5/4`. -/
lemma shell_moment_le {t : ℝ} (h : t ≤ 5/4) :
    (∫ w in (0:ℝ)..1, (2*w)*(2*w^2)*(2*t*w)) ≤ 2 := by
  rw [shell_moment_integral]
  linarith

end Neumann.YongLi.Overlap
