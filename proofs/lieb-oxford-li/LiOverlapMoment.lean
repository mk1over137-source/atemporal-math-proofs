module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import LiOverlapShell

@[expose] public section

/-! Weighted deviations on tangent balls as used in Yong Li v1 §5. -/
open MeasureTheory Set
noncomputable section
namespace Neumann.YongLi.Overlap
open Metric Filter
open scoped Topology
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.BlueprintVerify.ObstacleLift

local instance : IsFiniteMeasureOnCompacts raw.space :=
  IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top

/-- Continuous functions are integrable on balls for the normalized volume measure. -/
lemma continuous_ball {g : R3 → ℝ} (hg : Continuous g) (y : R3) (t : ℝ) :
    IntegrableOn g (ball y t) raw.space :=
  hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
    ball_subset_closedBall

/-- A tangent ball of positive radius `t` has normalized volume `t^3`. -/
lemma tangent_const (ω : R3) {t : ℝ} (ht : 0 < t) : tangent ω (fun _ => 1) t = t^3 := by
  unfold tangent Units.M Units.dxDensity
  rw [LiebOxford.BlueprintVerify.StoppingRadiusReduction.ballMass_const _ _ ht.le,c_cubed]
  field_simp

/-- A continuous positive function has strictly positive mass on a tangent ball of positive
radius. -/
lemma tangent_pos {ω : R3} {t : ℝ} (ht : 0 < t) {f : R3 → ℝ} (hf : Continuous f)
    (hp : ∀ x, 0 < f x) : 0 < tangent ω f t := by
  rw [tangent_eq]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (hp x).le) (continuous_ball hf _ _)).mpr
  have hs : Function.support f = univ := Set.eq_univ_of_forall fun x => (hp x).ne'
  rw [hs,univ_inter,Units.space,smul_apply,smul_eq_mul]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (pow_pos c_pos 3),
    Metric.measure_ball_pos volume _ ht⟩

/-- Tangent mass commutes with subtraction of continuous functions. -/
lemma tangent_sub (ω : R3) {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) : tangent ω (fun x => f x - g x) t = tangent ω f t - tangent ω g t := by
  rw [tangent_eq,tangent_eq,tangent_eq]
  exact integral_sub (continuous_ball hf _ _) (continuous_ball hg _ _)

/-- Bound the tangent mass of a nonnegative function by its integral over a containing ball
centered at the origin. -/
lemma tangent_le {ω : R3} (hω : ‖ω‖ = 1) {g : R3 → ℝ}
    (hg : Continuous g) (hgp : ∀ x, 0 ≤ g x) {t B : ℝ}
    (ht : 0 < t) (hB : 2*t ≤ B) :
    tangent ω g t ≤ ∫ x in ball (0:R3) B, g x ∂raw.space := by
  rw [tangent_eq]
  exact setIntegral_mono_set (continuous_ball hg _ _) (ae_of_all _ hgp)
    (Filter.Eventually.of_forall (fun _ hx => ball_subset_ball hB (tangent_ball_subset hω ht hx)))

/-- Optimize a family of quadratic bounds to recover the geometric mean estimate. -/
lemma weighted_comparison {v w b : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hv : ∀ k : ℝ, 0 ≤ k → 2*k*v ≤ k^2/2*b + 2*w) :
    v ≤ Real.sqrt (b*w) := by
  by_cases h : 0 < v
  · by_cases hm : 0 < b
    · have h1 := hv (2*v/b) (by positivity)
      field_simp at h1
      apply (sq_le_sq₀ h.le (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      linarith only [h1]
    · have hb0 := le_antisymm (le_of_not_gt hm) hb
      have h1 := hv ((w+1)/v) (by positivity)
      rw [hb0,mul_zero,zero_add,mul_assoc, div_mul_cancel₀ _ h.ne'] at h1
      linarith
  · exact (le_of_not_gt h).trans (Real.sqrt_nonneg _)

/-- Combine the first moment of the tangent ball and a weighted square bound on the positive
deviation to control its integral. -/
lemma tangent_deviation {ω : R3} (hω : ‖ω‖ = 1) {t B a : ℝ}
    (ht : 0 < t) (hB : 2*t ≤ B) (ha : 0 ≤ a)
    {v W : R3 → ℝ} (hv : Continuous v) (hW : Continuous W)
    (hw : ∀ x, 0 ≤ W x) (hd : ∀ x ∈ ball (0:R3) B, max (v x) 0 ^ 2 ≤ ‖x‖ * W x)
    (hi : (∫ x in ball (0:R3) B, W x ∂raw.space) ≤ a^2)
    (hM : tangent ω (fun x => ‖x‖) t ≤ 6/5*t^4) :
    tangent ω v t ≤ Real.sqrt (6/5)*t^2*a := by
  have he : Real.sqrt ((6/5*t^4)*a^2) = Real.sqrt (6/5)*t^2*a := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by positivity),
      mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  rw [← he]
  apply weighted_comparison (by positivity) (by positivity)
  intro k hk
  have h0 := tangent_le hω hW hw ht hB
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hM
    (show 0 ≤ k^2/2 by positivity)) (mul_le_mul_of_nonneg_left (h0.trans hi)
      (show (0:ℝ) ≤ 2 by norm_num)))
  rw [tangent_eq,tangent_eq,tangent_eq,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul, ← integral_add (continuous_ball (by fun_prop) _ _)
      (continuous_ball (by fun_prop) _ _)]
  refine setIntegral_mono_on (continuous_ball (by fun_prop) _ _) (continuous_ball
    (by fun_prop) _ _) measurableSet_ball (fun x hx => ?_)
  have hv0 : max (1-(1-v x)) 0 ^ 2 ≤ ‖x‖ * W x := by
    rw [sub_sub_cancel]
    exact hd x (ball_subset_ball hB (tangent_ball_subset hω ht hx))
  linarith only [young_weight hk (norm_nonneg x) (hw x) hv0]

end Neumann.YongLi.Overlap
