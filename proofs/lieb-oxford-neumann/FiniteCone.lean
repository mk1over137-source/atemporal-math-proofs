module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FiniteEnergy

@[expose] public section

/-!
# Raising one value with a cone

The excess squared slope is bounded by a first difference. Concavity of the
cone lets us choose a nonnegative quantity whose first difference gives the
bound. Translation invariance then leaves only the volume of a boundary shell.
-/

open Metric Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {B a Γ h : ℝ} {u w : V} {f : V → ℝ}

theorem max_cone_lip (hf : LipschitzWith 1 f) (a : ℝ) (u : V) :
    LipschitzWith 1 (fun x => max (f x) (a - dist x u)) := by
  have hc : LipschitzWith 1 (fun x => a - dist x u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul, abs_sub_comm]
    exact abs_dist_sub_le x y u
  simpa only [max_self] using hf.max hc

/-- Relative to the cone, replacing negative values by zero contracts distances. -/
private theorem max_edge (x y p q : ℝ) :
    (max x p - max y q)^2 - (x-y)^2 ≤
      2 * (p-q) * ((max x p - x) - (max y q - y)) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs (x-p) (y-q) 0) 2
  have ht (x p : ℝ) : max (x-p) 0 = max x p - p := by rw [← max_sub_sub_right, sub_self]
  rw [sq_abs, sq_abs, ht, ht] at h
  linarith only [h]

private theorem cone_concave (x u w : V) :
    2 * dist x u ≤ dist (x+w) u + dist (x-w) u := by
  have hn := norm_add_le (x+w-u) (x-w-u)
  rw [show x+w-u+(x-w-u) = (2:ℝ) • (x-u) by rw [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hn
  simpa only [dist_eq_norm] using hn

private def coneFlux (f : V → ℝ) (a Γ h : ℝ) (u w x : V) : ℝ :=
  h*Γ + (dist (x-w) u - dist x u) * ((max (f x) (a - dist x u) - f x) - Γ)

private theorem cone_height (hf : LipschitzWith 1 f) (ha : a ≤ f u + Γ) (hΓ : 0 ≤ Γ)
    (x : V) : max (f x) (a - dist x u) - f x ≤ Γ := by
  have hx : |f x - f u| ≤ dist x u := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hf.dist_le_mul x u
  exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith [(abs_le.mp hx).1]))

private theorem coneFlux_bounds (hf : LipschitzWith 1 f) (ha : a ≤ f u + Γ) (hΓ : 0 ≤ Γ)
    (hw : ‖w‖ = h) (x : V) :
    0 ≤ coneFlux f a Γ h u w x ∧ coneFlux f a Γ h u w x ≤ 2*h*Γ := by
  have hd : |dist (x-w) u - dist x u| ≤ h := by
    simpa only [dist_eq_norm_sub, sub_right_comm x w x, sub_self, zero_sub, norm_neg, hw]
      using abs_dist_sub_le (x-w) x u
  have hq : |(max (f x) (a - dist x u) - f x) - Γ| ≤ Γ := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cone_height hf ha hΓ x))]
    linarith [le_max_left (f x) (a - dist x u)]
  have he := mul_le_mul hd hq (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [← abs_mul, abs_le] at he
  unfold coneFlux
  constructor <;> linarith only [he.1,he.2]

private theorem coneFlux_edge (hf : LipschitzWith 1 f) (ha : a ≤ f u + Γ) (hΓ : 0 ≤ Γ)
    (h : ℝ) (w x : V) :
    ((max (f (x+w)) (a - dist (x+w) u) - max (f x) (a - dist x u)) / h)^2 -
      ((f (x+w) - f x) / h)^2 ≤
      2/h^2 * (coneFlux f a Γ h u w (x+w) - coneFlux f a Γ h u w x) := by
  rw [div_pow, div_pow, ← sub_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg h)
  unfold coneFlux
  rw [add_sub_cancel_right]
  have hmono := mul_nonneg (sub_nonneg.mpr (cone_concave x u w))
    (sub_nonneg.mpr (cone_height hf ha hΓ x))
  linarith only [hmono, max_edge (f (x+w)) (f x) (a - dist (x+w) u) (a - dist x u)]

private theorem cont_ball_int (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (ball (0:V) r) :=
  (hf.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0:V) r)).mono_set ball_subset_closedBall

/-- After translation the inner ball still fits in the outer one. Comparing
the integrals on these two domains costs at most the shell volume times M. -/
private theorem cone_shell {M : ℝ} (hf : Continuous f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hw : ‖w‖ = h) (B : ℝ) :
    (∫ x in ball (0:V) (B-h), f (x+w) - f x) ≤
      M * (volume.real (ball (0:V) B) - volume.real (ball (0:V) (B-h))) := by
  let S := ball (0:V) (B-h)
  let T := ball (0:V) B
  have hs : S ⊆ T := ball_subset_ball (sub_le_self _ (hw ▸ norm_nonneg w))
  have ht : ∀ x ∈ S, x+w ∈ T := by
    intro x hx
    refine mem_ball_zero_iff.mpr ((norm_add_le x w).trans_lt ?_)
    rw [hw]
    exact lt_sub_iff_add_lt.mp (mem_ball_zero_iff.mp hx)
  have hi : IntegrableOn f T := cont_ball_int hf _
  have hj : IntegrableOn (fun x => f (x+w)) S := cont_ball_int (by fun_prop) _
  have hshift : (∫ x in S, f (x+w)) ≤ ∫ x in T, f x := by
    have hle : S.indicator (fun x => f (x+w)) ≤ fun x => T.indicator f (x+w) := by
      intro x
      change S.indicator (fun y => f (y+w)) x ≤ T.indicator f (x+w)
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx,indicator_of_mem (ht x hx)]
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun y _ => (hb y).1) _
    have h := integral_mono (hj.integrable_indicator measurableSet_ball)
      ((hi.integrable_indicator measurableSet_ball).comp_add_right w) hle
    rwa [integral_add_right_eq_self,integral_indicator measurableSet_ball,
      integral_indicator measurableSet_ball] at h
  have hc : IntegrableOn (fun _ : V => M) T := integrableOn_const measure_ball_lt_top.ne
  have hc' := hc.mono_set hs
  have hrest : (∫ x in S, M - f x) ≤ ∫ x in T, M - f x :=
    setIntegral_mono_set (hc.sub hi) (Eventually.of_forall fun x => sub_nonneg.mpr (hb x).2)
      (Eventually.of_forall fun _ hx => hs hx)
  rw [integral_sub hc' (hi.mono_set hs),integral_sub hc hi,setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul] at hrest
  rw [integral_sub hj (hi.mono_set hs)]
  change _ ≤ M * (volume.real T - volume.real S)
  linarith only [hrest,hshift]

private theorem cone_axis (hf : LipschitzWith 1 f) (ha : a ≤ f u + Γ) (hΓ : 0 ≤ Γ)
    (hw : ‖w‖ = h) (hh : 0 < h) (hB : h < B) :
    (∫ x in ball (0:V) (B-h),
      ((max (f (x+w)) (a - dist (x+w) u) - max (f x) (a - dist x u)) / h)^2 -
      ((f (x+w) - f x) / h)^2) ≤ 12 * B^2 * Γ * (Real.pi*4/3) := by
  let F := coneFlux f a Γ h u w
  have hcf := hf.continuous
  have hc : Continuous F := by unfold F coneFlux; fun_prop
  have hs := cone_shell hc (coneFlux_bounds hf ha hΓ hw) hw B
  have hv (r : ℝ) (hr : 0 < r) :
      volume.real (ball (0:V) r) = r^3 * (Real.pi*4/3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hv B (hh.trans hB), hv (B-h) (sub_pos.mpr hB)] at hs
  calc
    _ ≤ ∫ x in ball (0:V) (B-h), 2/h^2 * (F (x+w) - F x) := by
      apply integral_mono (cont_ball_int (by fun_prop) _) (cont_ball_int (by fun_prop) _)
      exact fun x => coneFlux_edge hf ha hΓ h w x
    _ = 2/h^2 * ∫ x in ball (0:V) (B-h), F (x+w) - F x := integral_const_mul _ _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2/h^2)).trans ?_
      have hx : 0 ≤ (3*B-h)*Γ := mul_nonneg (by linarith) hΓ
      field_simp
      linarith only [mul_nonneg (sq_nonneg h) hx]

/-- A cone of excess height at most Γ raises the normalized energy by at
most 36 B² Γ. The vertex may lie anywhere. -/
theorem dirichlet_max_cone (hB : 0 < B) (hf : LipschitzWith 1 f)
    (ha : a ≤ f u + Γ) (hΓ : 0 ≤ Γ) :
    dirichlet B (fun x => max (f x) (a - dist x u)) ≤ dirichlet B f + 36*B^2*Γ := by
  let g := fun x => max (f x) (a - dist x u)
  have hg : LipschitzWith 1 g := max_cone_lip hf a u
  apply le_of_tendsto (meshEnergy_tendsto (B := B) hg.lipschitzOnWith)
  filter_upwards [step_tendsto.eventually (gt_mem_nhds hB)] with n hn
  have hp := step_pos n
  let S := ball (0:V) (B-step n)
  let A := fun (i : Fin 3) (x : V) =>
    ((g (x + step n • e i) - g x) / step n)^2 -
    ((f (x + step n • e i) - f x) / step n)^2
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) : IntegrableOn (A i) S := by
    have hcf := hf.continuous
    have hcg := hg.continuous
    unfold S
    apply cont_ball_int
    unfold A
    fun_prop
  have hd : (∫ x in S, pointCost n g x) - (∫ x in S, pointCost n f x) ≤
      36 * B^2 * Γ * (Real.pi*4/3) := by
    rw [← integral_sub (pointCost_integrable hg.lipschitzOnWith n)
      (pointCost_integrable hf.lipschitzOnWith n)]
    simp only [pointCost, ← Finset.sum_sub_distrib]
    change (∫ x in S, ∑ i, A i x) ≤ _
    rw [integral_finsetSum _ hi]
    calc
      _ ≤ ∑ _i : Fin 3, 12 * B^2 * Γ * (Real.pi*4/3) := by
        apply Finset.sum_le_sum
        intro i _
        have hw : ‖step n • e i‖ = step n := by
          rw [norm_smul, Real.norm_of_nonneg hp.le, OrthonormalBasis.norm_eq_one, mul_one]
        exact cone_axis hf ha hΓ hw hp hn
      _ = _ := by simp; ring
  refine le_trans ?_ (add_le_add_left (meshEnergy_le hf.lipschitzOnWith n) _)
  rw [← sub_le_iff_le_add', meshEnergy,meshEnergy,← mul_sub]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3/(4*Real.pi))).trans_eq ?_
  field_simp

end Neumann
