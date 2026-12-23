module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import FourthGap

@[expose] public section

/-!
# Approximation from below by dyadic differences

Restricting the starting points by one step keeps both evaluations in the
ball. On halving the step, the original and translated starting points
belong to the enlarged domain, so convexity gives monotonicity.
-/

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {B : ℝ} {f : V → ℝ} {x : V}

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_tendsto : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem step_double (n : ℕ) : step n = step (n+1) + step (n+1) := by
  unfold step
  rw [pow_succ]
  ring

/-- Normalized integral of squared forward differences on the ball trimmed by one step. -/
def meshEnergy (B : ℝ) (n : ℕ) (f : V → ℝ) : ℝ :=
  3/(4*Real.pi) * ∫ x in ball (0:V) (B-step n), pointCost n f x

theorem step_base_mem (n : ℕ) (hx : x ∈ ball (0:V) (B-step n)) :
    x ∈ closedBall (0:V) B :=
  ball_subset_closedBall (ball_subset_ball (sub_le_self B (step_pos n).le) hx)

private theorem step_shift (n : ℕ) (hx : x ∈ ball (0:V) (B-step n)) (i : Fin 3) :
    x + step n • δ i ∈ ball (0:V) B := by
  apply mem_ball_zero_iff.mpr
  apply lt_of_le_of_lt (norm_add_le ..)
  rw [norm_smul, Real.norm_of_nonneg (step_pos n).le, OrthonormalBasis.norm_eq_one, mul_one]
  exact lt_sub_iff_add_lt.mp (mem_ball_zero_iff.mp hx)

theorem step_mem (n : ℕ) (hx : x ∈ ball (0:V) (B-step n)) (i : Fin 3) :
    x + step n • δ i ∈ closedBall (0:V) B :=
  ball_subset_closedBall (step_shift n hx i)

theorem step_lipschitz (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (n : ℕ) (hx : x ∈ ball (0:V) (B-step n)) (i : Fin 3) :
    |(f (x + step n • δ i) - f x) / step n| ≤ 1 := by
  rw [abs_div, abs_of_pos (step_pos n), div_le_iff₀ (step_pos n), one_mul]
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_self_add_left, norm_smul,
    Real.norm_of_nonneg (step_pos n).le, OrthonormalBasis.norm_eq_one, mul_one]
    using hf.dist_le_mul _ (step_mem n hx i) _ (step_base_mem n hx)

private def axisCost (n : ℕ) (f : V → ℝ) (i : Fin 3) (x : V) : ℝ :=
  ((f (x + step n • δ i) - f x) / step n)^2

private theorem axisCost_le (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (n : ℕ) (hx : x ∈ ball (0:V) (B-step n)) (i : Fin 3) : axisCost n f i x ≤ 1 := by
  simpa only [axisCost, sq_abs, one_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (step_lipschitz hf n hx i) 2

theorem pointCost_le (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (n : ℕ) (hx : x ∈ ball (0:V) (B-step n)) : pointCost n f x ≤ 3 := by
  calc
    _ ≤ ∑ _i : Fin 3, (1:ℝ) := Finset.sum_le_sum fun i _ => axisCost_le hf n hx i
    _ = 3 := by simp

theorem pointCost_nonneg (n : ℕ) (f : V → ℝ) (x : V) : 0 ≤ pointCost n f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem axisCost_integrable (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (n : ℕ) (i : Fin 3) : IntegrableOn (axisCost n f i) (ball (0:V) (B-step n)) := by
  have hc : ContinuousOn (fun x => f (x + step n • δ i)) (ball (0:V) (B-step n)) :=
    hf.continuousOn.comp' (continuousOn_id.add continuousOn_const) fun _ hx => step_mem n hx i
  have hd : ContinuousOn (axisCost n f i) (ball (0:V) (B-step n)) :=
    ((hc.sub (hf.continuousOn.mono fun _ hx => step_base_mem n hx)).div_const _).pow 2
  refine (integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).mono'
    (hd.aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ axisCost n f i x from sq_nonneg _)]
  exact axisCost_le hf n hx i

theorem pointCost_integrable (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (n : ℕ) : IntegrableOn (pointCost n f) (ball (0:V) (B-step n)) :=
  integrable_finsetSum Finset.univ fun i _ => axisCost_integrable hf n i

private theorem split_axis (n : ℕ) (f : V → ℝ) (i : Fin 3) (x : V) :
    axisCost n f i x ≤
      (axisCost (n+1) f i x + axisCost (n+1) f i (x + step (n+1) • δ i)) / 2 := by
  have h (a b c t : ℝ) : ((c-a)/(t+t))^2 ≤ (((b-a)/t)^2 + ((c-b)/t)^2)/2 := by
    rw [← two_mul, div_mul_eq_div_div, div_right_comm,
      show (c-a)/t = (b-a)/t + (c-b)/t by rw [← add_div]; ring]
    nlinarith only [sq_nonneg ((b-a)/t - (c-b)/t)]
  unfold axisCost
  rw [add_assoc x, ← add_smul, ← step_double]
  conv => lhs; arg 1; arg 2; rw [step_double n]
  exact h _ _ _ _

private theorem axis_mono (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (n : ℕ) (i : Fin 3) :
    (∫ x in ball (0:V) (B-step n), axisCost n f i x) ≤
      ∫ x in ball (0:V) (B-step (n+1)), axisCost (n+1) f i x := by
  let F (k : ℕ) := (ball (0:V) (B-step k)).indicator (axisCost k f i)
  let v := step (n+1) • δ i
  have hi (k : ℕ) : Integrable (F k) :=
    (axisCost_integrable hf k i).integrable_indicator measurableSet_ball
  have hp (k : ℕ) (x : V) : 0 ≤ F k x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) x
  have h : F n ≤ fun x => (F (n+1) x + F (n+1) (x+v)) / 2 := by
    intro x
    by_cases hx : x ∈ ball (0:V) (B-step n)
    · have hx' : x ∈ ball (0:V) (B-step (n+1)) :=
        ball_subset_ball (by linarith [step_double n, step_pos (n+1)]) hx
      have hv : x+v ∈ ball (0:V) (B-step (n+1)) := by
        apply step_shift (n+1) _ i
        rwa [sub_sub, ← step_double]
      simp only [F, indicator_of_mem hx, indicator_of_mem hx', indicator_of_mem hv]
      exact split_axis n f i x
    · rw [show F n x = 0 from indicator_of_notMem hx _]
      exact div_nonneg (add_nonneg (hp _ _) (hp _ _)) (by norm_num)
  have hr := (hi (n+1)).comp_add_right v
  have h' := integral_mono (hi n) (((hi (n+1)).add hr).div_const 2) h
  rw [integral_div, integral_add' (hi (n+1)) hr,
    integral_add_right_eq_self, add_self_div_two] at h'
  simpa only [F, integral_indicator measurableSet_ball] using h'

theorem meshEnergy_mono (hf : LipschitzOnWith 1 f (closedBall 0 B)) :
    Monotone (fun n => meshEnergy B n f) := by
  apply monotone_nat_of_le_succ
  intro n
  have he (k : ℕ) : (∫ x in ball (0:V) (B-step k), pointCost k f x) =
      ∑ i, ∫ x in ball (0:V) (B-step k), axisCost k f i x :=
    integral_finsetSum Finset.univ fun i _ => axisCost_integrable hf k i
  unfold meshEnergy
  rw [he, he]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => axis_mono hf n i) (by positivity)

private theorem pointCost_tendsto (hd : DifferentiableAt ℝ f x) :
    Tendsto (fun n => pointCost n f x) atTop (𝓝 (‖fderiv ℝ f x‖^2)) := by
  have hs : Tendsto step atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_tendsto, Eventually.of_forall fun n => (step_pos n).ne'⟩
  have he : ∑ i, ((fderiv ℝ f x) (δ i))^2 = ‖fderiv ℝ f x‖^2 := by
    simpa only [inner_gradient_left, show ‖gradient f x‖ = ‖fderiv ℝ f x‖ by
      rw [gradient, LinearIsometryEquiv.norm_map]] using (δ).sum_sq_inner_left (gradient f x)
  rw [← he]
  unfold pointCost
  apply tendsto_finsetSum
  intro i _
  have hi := (hd.hasFDerivAt.hasLineDerivAt (δ i)).tendsto_slope_zero.comp hs
  simpa only [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hi.pow 2

theorem meshEnergy_tendsto (hf : LipschitzOnWith 1 f (closedBall 0 B)) :
    Tendsto (fun n => meshEnergy B n f) atTop (𝓝 (dirichlet B f)) := by
  let F (n : ℕ) := (ball (0:V) (B-step n)).indicator (pointCost n f)
  have hi (n : ℕ) : Integrable (F n) :=
    (pointCost_integrable hf n).integrable_indicator measurableSet_ball
  have he (n : ℕ) : meshEnergy B n f =
      3/(4*Real.pi) * ∫ x in ball (0:V) B, F n x := by
    unfold meshEnergy F
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_self_of_subset_right (ball_subset_ball (sub_le_self _ (step_pos n).le))]
  simp only [he, dirichlet]
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence (fun _ => (3:ℝ))
    (fun n => (hi n).aestronglyMeasurable.restrict)
    (integrableOn_const measure_ball_lt_top.ne) ?_ ?_
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ ball (0:V) (B-step n)
    · rw [show F n x = pointCost n f x from indicator_of_mem hx _,
        Real.norm_of_nonneg (pointCost_nonneg ..)]
      exact pointCost_le hf n hx
    · rw [show F n x = 0 from indicator_of_notMem hx _, norm_zero]
      norm_num
  · filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (hf.ae_differentiableWithinAt_of_mem (μ := volume))] with x hx hd
    have hdiff := (hd (ball_subset_closedBall hx)).differentiableAt
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
    apply (pointCost_tendsto hdiff).congr'
    filter_upwards [step_tendsto.eventually (gt_mem_nhds (sub_pos.mpr
      (mem_ball_zero_iff.mp hx)))] with n hn
    have hxn : x ∈ ball (0:V) (B-step n) := mem_ball_zero_iff.mpr (by linarith)
    exact (indicator_of_mem hxn _).symm

theorem meshEnergy_le (hf : LipschitzOnWith 1 f (closedBall 0 B)) (n : ℕ) :
    meshEnergy B n f ≤ dirichlet B f :=
  (meshEnergy_mono hf).ge_of_tendsto (meshEnergy_tendsto hf) n

theorem meshEnergy_pointwise {g : ℕ → V → ℝ}
    (hg : ∀ n, LipschitzWith 1 (g n)) (_hf : LipschitzWith 1 f)
    (hc : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) (k : ℕ) :
    Tendsto (fun n => meshEnergy B k (g n)) atTop (𝓝 (meshEnergy B k f)) := by
  unfold meshEnergy
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence (fun _ => (3:ℝ))
    (fun n => (pointCost_integrable (hg n).lipschitzOnWith k).aestronglyMeasurable)
    (integrableOn_const measure_ball_lt_top.ne) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (pointCost_nonneg ..)]
    exact pointCost_le (hg n).lipschitzOnWith k hx
  · filter_upwards with x
    unfold pointCost
    apply tendsto_finsetSum
    intro i _
    exact (((hc _).sub (hc _)).div_const _).pow 2

end Neumann
