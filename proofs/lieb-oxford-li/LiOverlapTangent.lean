module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic
public import LO_C0_X_Ball

@[expose] public section

/-! Moving tangent balls for Yong Li, Hexagon 2612.02335v1 §5.
The proof uses the Pálsson archive v1.1 volume, ball derivatives and
sphere means. We differentiate in the radius, avoiding the singular
inverse volume derivative at zero. -/
open MeasureTheory Set
noncomputable section
namespace Neumann.YongLi.Overlap
open Metric Filter
open scoped Topology
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.BlueprintVerify.ObstacleLift

/-- Mass of the ball of radius `t` centered at `t • ω`, tangent to the origin for unit `ω` and
positive `t`. -/
def tangent (ω : R3) (h : R3 → ℝ) (t : ℝ) : ℝ := raw.M h (t • ω) t

/-- Spherical mean weighted by the normal velocity of the moving ball. -/
def shell (ω : R3) (h : R3 → ℝ) (t : ℝ) : ℝ :=
  ∫ n : A.Sphere, h (t • ω + t • n.1) * (1 + inner ℝ n.1 ω) ∂unitSphereMeasure

/-- For a continuous density the shell mean varies continuously with the radius. -/
lemma shell_cont (ω : R3) {h : R3 → ℝ} (hc : Continuous h) :
    Continuous (shell ω h) := by
  apply A.continuous_sphere_integral
  unfold Function.uncurry
  fun_prop

/-- Decompose the shell integral into the spherical mean and the projection of the first
spherical moment. -/
lemma shell_mean (ω : R3) {h : R3 → ℝ} (hc : Continuous h) (t : ℝ) :
    shell ω h t = sphereMean h (t • ω) t + inner ℝ (sphereMoment h (t • ω) t) ω := by
  have hi := A.sphere_integrable (f := fun n : A.Sphere =>
    h (t • ω + t • n.1) • n.1) (by fun_prop)
  unfold shell sphereMean sphereMoment
  rw [real_inner_comm ω _, ← integral_inner hi ω, ← integral_add
    (A.sphere_integrable (by fun_prop)) (A.sphere_integrable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_comm n.1 ω]
  ring

/-- The shell mean of the constant function one is one. -/
lemma shell_const (ω : R3) (t : ℝ) : shell ω (fun _ => 1) t = 1 := by
  simp [shell_mean ω continuous_const, sphereMean, sphereMoment,
    X.integral_unit_direction, integral_const, probReal_univ]

/-- At positive radius the derivative of the tangent mass is the shell mean times the normalized
surface area. -/
lemma tangent_deriv (ω : R3) {h : R3 → ℝ} (hc : ContDiff ℝ 1 h)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tangent ω h) (3*t^2 * shell ω h t) t := by
  let M := fun p : R3 × ℝ => raw.M h p.1 p.2
  let y := t • ω
  have h1 : ContDiff ℝ 1 (raw.dxDensity h) := contDiff_const.mul hc
  have hm : DifferentiableAt ℝ M (y,t) :=
    ((A.ballMass_smooth_pos (n:=1) h1).contDiffAt
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd).mem_nhds ht)).differentiableAt
        (by norm_num)
  let D := fderiv ℝ M (y,t)
  have left : D (ω,0) = inner ℝ (raw.V h y t) ω := by
    have hpart : HasFDerivAt (M ∘ (fun z : R3 => (z,t))) (innerSL ℝ (raw.V h y t)) y :=
      hasGradientAt_iff_hasFDerivAt.mp (X.raw_M_grad hc y ht)
    have he := (hm.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)).unique hpart
    exact DFunLike.congr_fun he ω
  have right : D (0,1) = raw.P h y t := by
    have he := (hm.hasFDerivAt.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) y t)).unique
      (X.raw_M_deriv hc.continuous y ht).hasFDerivAt
    simpa [D, ContinuousLinearMap.smulRight_apply] using DFunLike.congr_fun he 1
  have hs : HasDerivAt (fun s : ℝ => s • ω) ω t := by
    simpa using (hasDerivAt_id' t).smul_const ω
  have hpath := hs.prodMk (hasDerivAt_id' t)
  refine (hm.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s • ω,s)) t hpath).congr_deriv ?_
  change D (ω,1) = _
  rw [show ((ω,1) : R3 × ℝ) = (ω,0) + (0,1) by simp,
    map_add,left,right,X.raw_V_eq,X.raw_P_eq,real_inner_smul_left,shell_mean ω hc.continuous]
  dsimp [y]
  ring

/-- Write the tangent mass as an integral with respect to normalized volume. -/
lemma tangent_eq (ω : R3) (h : R3 → ℝ) (t : ℝ) :
    tangent ω h t = ∫ y in ball (t • ω) t, h y ∂raw.space := by
  change (∫ y in ball (t • ω) t, c^3*h y) = _
  rw [integral_const_mul,Units.space, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3), smul_eq_mul]

end Neumann.YongLi.Overlap
