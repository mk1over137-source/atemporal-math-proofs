-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedRatio

@[expose] public section

/-! # Finite mass whenever one confinement coefficient is positive -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}
variable {ι : Type} [Fintype ι] (S : Shells ι) {h : ℝ}

-- Adapted from HeatBalanceWeight in the point comparison.
theorem Shells.moments (i : ι) (hi : 0 < S.a i) :
    Integrable (S.weight (n := n)) ∧
    Integrable (fun x : Space n => S.weight x * ‖x‖ ^ 3) := by
  let B := S.R i
  let m := S.a i
  have hm : 0 < m := hi
  let h := 1/m
  have hh : 0 < h := by unfold h; positivity
  let C := Real.exp (m/2 * B^2) *
    (Real.pi / (1/(4*h))) ^ ((Module.finrank ℝ (Space n) : ℝ)/2)
  have hC : 0 < C := by unfold C; positivity
  have he (d : ℝ) (hd : 0 ≤ d) : Real.exp (-(m / 2) * (max 0 (d-B))^2) ≤ C * heatDensity n h d := by
    have hu : d^2 ≤ 2*(max 0 (d-B))^2 + 2*B^2 := by
      let u := max 0 (d-B)
      have hv : 0 ≤ u := le_max_left _ _
      have hk : d ≤ u+B := by linarith only [show d-B ≤ u from le_max_right _ _]
      change d^2 ≤ 2*u^2 + 2*B^2
      nlinarith only [pow_le_pow_left₀ hd hk 2,sq_nonneg (u-B)]
    unfold heatDensity C
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show 1 / (4*h) = m/4 by unfold h; field_simp]
    linarith only [mul_le_mul_of_nonneg_left hu hm.le]
  have hf (x : Space n) : S.weight x ≤ C * heatDensity n h ‖x‖ := by
    apply le_trans _ (he ‖x‖ (norm_nonneg _))
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_le_neg_iff]
    exact Finset.single_le_sum (f := fun i => shell (S.R i) (S.a i) x)
      (fun j _ => mul_nonneg (div_nonneg (S.ha j) (by norm_num)) (sq_nonneg _))
      (Finset.mem_univ i)
  constructor
  · apply ((heatDensity_integrable n hh).const_mul C).mono'
      (S.cont_weight (n := n)).aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (S.weight_nn _)]; exact hf x
  · have hc : Continuous (fun x : Space n => S.weight x * ‖x‖^3) :=
      (S.cont_weight (n := n)).mul (continuous_norm.pow 3)
    apply ((heatDensity_integrable n (show 0 < 2*h by positivity)).const_mul
      (C * (heatInflate n * (h * Real.sqrt h)))).mono' hc.aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (S.weight_nn _) (by positivity))]
    refine (mul_le_mul_of_nonneg_right (hf x) (by positivity)).trans ?_
    rw [mul_assoc, mul_assoc C (heatInflate n * _)]
    exact mul_le_mul_of_nonneg_left (heatDensity_third (n := n) hh _ (norm_nonneg x)) hC.le

end Weighted
