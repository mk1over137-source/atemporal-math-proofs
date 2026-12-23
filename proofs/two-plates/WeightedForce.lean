-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedModel

@[expose] public section

/-! # Bound the error of a trapezoid rule for the summed drift -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

-- The single-radius argument is adapted from HeatBalance in the Neumann companion.
variable {B m : ℝ}
theorem ballProj_error (hB : 0 < B) (x : Space n) :
    ‖x - ballProj B x‖ = max 0 (‖x‖-B) := by
  rcases le_or_gt ‖x‖ B with hx|hx
  · rw [ballProj,ite_eq_left hx,sub_self,norm_zero,max_eq_left (sub_nonpos.mpr hx)]
  have h0 := hB.trans hx
  rw [ballProj,ite_eq_right hx.not_ge,max_eq_right (sub_nonneg.mpr hx.le),
    show x - (B / ‖x‖) • x = (1-B/‖x‖) • x by rw [sub_smul,one_smul],
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one h0).mpr hx.le)),
    sub_mul,one_mul,div_mul_cancel₀ _ h0.ne']

private theorem residual_bound (hB : 0 < B) (hm : 0 ≤ m) (x : Space n) :
    ‖m • (x - ballProj B x)‖ ≤ m*‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg hm,ballProj_error hB]
  exact mul_le_mul_of_nonneg_left (max_le (norm_nonneg _) (sub_le_self _ hB.le)) hm

theorem shell_trapezoid (hB : 0 < B) (hm : 0 ≤ m) (x y : Space n) :
    shell B m y - shell B m x -
      ⟪y-x,m • (x - ballProj B x) + m • (y - ballProj B y)⟫_ℝ / 2 ≤ m/2 * ‖y-x‖^2 := by
  have hp : max 0 (‖y‖-B) ≤ ‖y-ballProj B x‖ := by
    refine max_le (norm_nonneg _) ?_
    exact (sub_le_sub_left ((norm_ballProj hB.le x).le.trans (min_le_right _ _)) _).trans
      (norm_sub_norm_le _ _)
  have hu := pow_le_pow_left₀ (le_max_left _ _) hp 2
  rw [show y-ballProj B x = (y-x)+(x-ballProj B x) by abel,norm_add_sq_real] at hu
  have hl := (ballProj_lipschitz hB.le).dist_le_mul y x
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at hl
  have hi : ⟪y-x,ballProj B y - ballProj B x⟫_ℝ ≤ ‖y-x‖^2 := by
    rw [sq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
  have hc : ⟪y-x,x-ballProj B x⟫_ℝ ≤ ⟪y-x,y-ballProj B y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,inner_sub_right] at hi
    rw [inner_sub_right,inner_sub_right]
    linarith only [hi]
  rw [shell,shell,← ballProj_error hB x,
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left hu hm,mul_le_mul_of_nonneg_left hc hm]


variable {ι : Type} [Fintype ι] (S : Shells ι)

theorem Shells.force_bound (x : Space n) : ‖S.force x‖ ≤ S.A * ‖x‖ := by
  rw [A, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    residual_bound (S.hR i) (S.ha i) x)

theorem Shells.trapezoid (x y : Space n) :
    S.V y - S.V x - ⟪y-x, S.force x + S.force y⟫_ℝ / 2 ≤ S.A / 2 * ‖y-x‖ ^ 2 := by
  unfold V force A
  rw [← Finset.sum_add_distrib, inner_sum, Finset.sum_div, Finset.sum_div,
    Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => shell_trapezoid (S.hR i) (S.ha i) _ _

theorem Shells.A_nn : 0 ≤ S.A := Finset.sum_nonneg fun i _ => S.ha i

theorem Shells.cont_weight : Continuous (S.weight (n := n)) := by
  unfold weight V shell
  fun_prop

theorem Shells.cont_force : Continuous (S.force (n := n)) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_const (y := S.a i)).smul
    (continuous_id.sub (ballProj_lipschitz (n := n) (S.hR i).le).continuous)

theorem Shells.weight_nn (x : Space n) : 0 ≤ S.weight x := (Real.exp_pos _).le

end Weighted
