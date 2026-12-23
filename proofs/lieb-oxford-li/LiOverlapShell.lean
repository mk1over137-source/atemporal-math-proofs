module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import Mathlib.Geometry.Manifold.SmoothApprox
public import LiOverlapTangent
public import LiOverlapEnergy

@[expose] public section

/-! Yong Li v1 §5, moving-ball shortfall. We prove the integrated shell
bound for continuous nonnegative error majorants by approximation from
above. The assumptions include the first-moment bound for the sphere. -/
open MeasureTheory Set
noncomputable section
namespace Neumann.YongLi.Overlap
open Metric Filter
open scoped Topology
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.BlueprintVerify.ObstacleLift

/-- The shell mean preserves pointwise order when the direction has unit length. -/
lemma shell_mono {ω : R3} (hw : ‖ω‖ = 1) {f g : R3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ x, f x ≤ g x) (t : ℝ) :
    shell ω f t ≤ shell ω g t := by
  unfold shell
  apply integral_mono (A.sphere_integrable (by fun_prop)) (A.sphere_integrable (by fun_prop))
  intro n
  refine mul_le_mul_of_nonneg_right (hle _) ?_
  have hn : ‖n.val‖ = 1 := norm_eq_of_mem_sphere n
  have h := abs_real_inner_le_norm n.val ω
  rw [hn,hw] at h
  linarith [(abs_le.mp h).1]

/-- The shell mean is additive on continuous functions. -/
lemma shell_add (ω : R3) {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    shell ω (fun x => f x + g x) t = shell ω f t + shell ω g t := by
  unfold shell
  simp only [add_mul]
  exact integral_add (A.sphere_integrable (by fun_prop)) (A.sphere_integrable (by fun_prop))

/-- A constant scalar factors out of the shell mean. -/
lemma shell_smul (ω : R3) (k : ℝ) (f : R3 → ℝ) (t : ℝ) :
    shell ω (fun x => k*f x) t = k*shell ω f t := by
  unfold shell
  simp only [mul_assoc, integral_const_mul]

/-- Linearize the pointwise shortfall using a nonnegative parameter and a weighted square bound. -/
lemma young_weight {k v b w : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hv : max (1-v) 0 ^ 2 ≤ b*w) :
    2*k*1 + (-2*k)*v ≤ (k^2/2)*b + 2*w := by
  by_cases h : v ≤ 1
  · rw [max_eq_left (by linarith : 0 ≤ 1-v)] at hv
    have hsq : (2*k*(1-v))^2 ≤ ((k^2/2)*b+2*w)^2 := by
      linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg k),sq_nonneg (k^2*b-4*w)]
    have h1 := (sq_le_sq₀ (show 0 ≤ 2*k*(1-v) by
      have := sub_nonneg.mpr h; positivity) (by positivity)).mp hsq
    linarith
  · linarith only [mul_nonneg hk (sub_nonneg.mpr (le_of_not_ge h)),
      mul_nonneg (sq_nonneg k) hb,hw]

/-- The first shell moment bound controls the squared shortfall of the shell mean by twice the
shell mean of the weight. -/
lemma shell_square {ω : R3} (hω : ‖ω‖ = 1) {f W : R3 → ℝ} (hf : Continuous f)
    (hW : Continuous W) (hw : ∀ x, 0 ≤ W x)
    (hc : ∀ x, max (1-f x) 0 ^ 2 ≤ ‖x‖ * W x)
    {t : ℝ} (hM : shell ω (fun x => ‖x‖) t ≤ 2) :
    max (1-shell ω f t) 0 ^ 2 ≤ 2 * shell ω W t := by
  let k := max (1-shell ω f t) 0
  have hk : 0 ≤ k := le_max_right _ _
  have h := shell_mono hω (f := fun x => 2*k*1+(-2*k)*f x)
    (g := fun x => k^2/2*‖x‖+2*W x) (by fun_prop) (by fun_prop)
    (fun x => young_weight hk (norm_nonneg x) (hw x) (hc x)) t
  rw [shell_add ω (by fun_prop) (by fun_prop),shell_add ω (by fun_prop) (by fun_prop),
      shell_smul,shell_smul,shell_smul,shell_smul,shell_const] at h
  have hkm : k*(1-shell ω f t) = k^2 := by
    dsimp [k]
    rcases le_total 0 (1-shell ω f t) with ht|ht
    · rw [max_eq_left ht]; ring
    · rw [max_eq_right ht]; ring
  change k^2 ≤ _
  linarith only [h,hkm,mul_le_mul_of_nonneg_left hM (sq_nonneg k)]

/-- A tangent ball of radius `t` lies in the ball of radius `2*t` centered at the origin. -/
lemma tangent_ball_subset {ω : R3} (hω : ‖ω‖ = 1) {t : ℝ} (ht : 0 < t) :
    ball (t • ω) t ⊆ ball (0:R3) (2*t) := by
  intro x hx
  rw [mem_ball_zero_iff]
  rw [mem_ball,dist_eq_norm] at hx
  have h2 := norm_le_norm_sub_add x (t • ω)
  rw [norm_smul,hω,Real.norm_of_nonneg ht.le] at h2
  linarith

/-- A nonnegative function has nonnegative tangent mass. -/
lemma tangent_nonneg {ω : R3} {f : R3 → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    0 ≤ tangent ω f t := by
  rw [tangent_eq]
  exact integral_nonneg fun x => hf x

/-- Control the terminal tangent mass by integrating a nonnegative majorant over the surrounding
ball and a constant over the tangent ball. -/
lemma tangent_upper {ω : R3} (hω : ‖ω‖ = 1) {f W : R3 → ℝ} (hf : Continuous f)
    (hW : Continuous W) (hw : ∀ x, 0 ≤ W x) (b : ℝ)
    (hle : ∀ x, f x ≤ W x + b) :
    tangent ω f (5/4) ≤
    (∫ x in ball (0:R3) (5/2), W x ∂raw.space) + b*(5/4)^3 := by
  have : IsFiniteMeasureOnCompacts raw.space :=
    IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top
  let A₁ := ball ((5/4:ℝ) • ω) (5/4)
  have hi : IntegrableOn W A₁ raw.space := hW.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have hi' : IntegrableOn W (ball 0 (5/2)) raw.space := hW.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have hj : IntegrableOn f A₁ raw.space := hf.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have hc : IntegrableOn (fun _ => b) A₁ raw.space :=
    integrableOn_const measure_ball_lt_top.ne
  have he : (∫ x in A₁, b ∂raw.space) = b*(5/4)^3 := by
    change (∫ x in ball ((5/4:ℝ) • ω) (5/4), b ∂raw.space) = _
    rw [← tangent_eq]
    unfold tangent Units.M Units.dxDensity
    rw [LiebOxford.BlueprintVerify.StoppingRadiusReduction.ballMass_const _ _ (by norm_num),
      c_cubed]
    field_simp
  rw [tangent_eq]
  apply (setIntegral_mono_on hj (hi.add hc) measurableSet_ball (fun x _ => hle x)).trans
  simp only [Pi.add_apply]
  rw [integral_add hi hc,he]
  refine add_le_add_left (setIntegral_mono_set hi' (ae_of_all _ hw) ?_) _
  apply Filter.Eventually.of_forall
  intro y hy
  exact (show A₁ ⊆ ball (0:R3) (5/2) by
    simpa only [show (2:ℝ)*(5/4) = 5/2 by norm_num] using tangent_ball_subset hω (show (0:ℝ) < 5/4 by norm_num)) hy


/-- Approximation from above avoids differentiating W at the tangent point. -/
theorem shell_integrated {ω : R3} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 < r) (hu : r ≤ 5/4)
    {W : R3 → ℝ} (hW : Continuous W) (hw : ∀ x, 0 ≤ W x) :
    (∫ t in r..(5/4), 3*t^2 * shell ω W t) ≤ ∫ x in ball (0:R3) (5/2), W x ∂raw.space := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,hg,hgw,_⟩ := hW.exists_contDiff_approx 1
    (ε := fun _ => ε/4) continuous_const (fun _ => by positivity)
  let f := fun x => g x + ε/4
  have hf : ContDiff ℝ 1 f := hg.add contDiff_const
  have hfb (x) : W x ≤ f x ∧ f x ≤ W x + ε/2 := by
    have hh := hgw x
    rw [Real.dist_eq, abs_lt] at hh
    dsimp [f]
    constructor <;> linarith
  have hi (k : R3 → ℝ) (hc : Continuous k) :
      IntervalIntegrable (fun t => 3*t^2 * shell ω k t) volume r (5/4) :=
    ((continuous_const.mul (continuous_id.pow 2)).mul
      (shell_cont ω hc)).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := tangent ω f) (f' := fun t => 3*t^2 * shell ω f t)
    (fun t ht => tangent_deriv ω hf (hr.trans_le ((uIcc_of_le hu ▸ ht : t ∈ Icc r (5/4))).1))
    (hi f hf.continuous)
  refine (intervalIntegral.integral_mono_on hu (hi W hW) (hi f hf.continuous)
    (fun t _ => mul_le_mul_of_nonneg_left
      (shell_mono hω hW hf.continuous (fun x => (hfb x).1) t) (by positivity))).trans ?_
  rw [he]
  have h1 := tangent_nonneg (ω := ω) (fun x => (hw x).trans (hfb x).1) r
  have h2 := tangent_upper hω hf.continuous hW hw (ε/2) (fun x => (hfb x).2)
  linarith only [h1,h2,hε]

/-- Integrate the shell estimate to bound the total weighted shortfall by twice the spatial
square budget. -/
theorem integrated_shortfall {ω : R3} (hω : ‖ω‖ = 1) {r z : ℝ} (hr : 0 < r) (hu : r ≤ 5/4)
    {f W : R3 → ℝ} (hf : Continuous f) (hW : Continuous W) (hw : ∀ x, 0 ≤ W x)
    (hc : ∀ x, max (1-f x) 0 ^ 2 ≤ ‖x‖ * W x)
    (hint : (∫ x in ball (0:R3) (5/2), W x ∂raw.space) ≤ z^2)
    (hM : ∀ t ∈ Icc r (5/4), shell ω (fun x => ‖x‖) t ≤ 2) :
    (∫ t in r..(5/4), shortfall (shell ω f) t) ≤ 2*z^2 := by
  have h1 := shell_cont ω hf
  have h2 := shell_cont ω hW
  have h3 : Continuous (shortfall (shell ω f)) := by unfold shortfall; fun_prop
  have h4 : Continuous (fun t : ℝ => 2*(3*t^2*shell ω W t)) := by fun_prop
  refine (intervalIntegral.integral_mono_on hu (h3.intervalIntegrable _ _)
    (h4.intervalIntegrable _ _) ?_).trans ?_
  · intro t ht
    unfold shortfall
    linarith only [mul_le_mul_of_nonneg_left (shell_square hω hf hW hw hc (hM t ht)) (sq_nonneg t)]
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((shell_integrated hω hr hu hW hw).trans hint) (by norm_num)

end Neumann.YongLi.Overlap
