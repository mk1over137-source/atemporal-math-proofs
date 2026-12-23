module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Packing

@[expose] public section

/-!
## Checked numerical constants in the packing application

To evaluate log((1+θ)/(1-θ)), first remove the factor 2^5.
Then a five-term atanh sum at -113587/1084173 suffices.
-/
noncomputable section
open Set Real
namespace Neumann
namespace Example

/-- Reference correction cost before optimizing the regular interaction. -/
def oldCost (B b : ℝ) : ℝ :=
  let θ := b^2/B^2
  4*θ/B * (1/(1-θ)+1)

theorem log_est :
    (3.25542748 : ℝ) < log ((1+(2.415:ℝ)^2/2.51^2)/(1-(2.415:ℝ)^2/2.51^2)) ∧
    log ((1+(2.415:ℝ)^2/2.51^2)/(1-(2.415:ℝ)^2/2.51^2)) < 3.25542750 := by
  let x : ℝ := -113587/1084173
  have hx : |x| < 1 := by norm_num [x]
  have hx' : (1+(2.415:ℝ)^2/2.51^2)/(1-(2.415:ℝ)^2/2.51^2) =
      2^5 * ((1+x)/(1-x)) := by norm_num [x]
  rw [hx', log_mul (by norm_num) (by norm_num [x]), log_pow]
  have h := abs_le.mp (Real.sum_range_sub_log_div_le hx 5)
  norm_num [x, Finset.sum_range_succ] at h ⊢
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem log_band :
    (0.1603426 : ℝ) < log ((1+0.08)/(1-0.08)) ∧ log ((1+0.08)/(1-0.08)) < 0.1603427 := by
  have h := abs_le.mp (Real.sum_range_sub_log_div_le (x := 0.08) (by norm_num) 4)
  norm_num [Finset.sum_range_succ] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem new_interval : 12.49547 < offset 2.51 2.415 ∧ offset 2.51 2.415 < 12.49548 := by
  have h := log_est
  rw [log_div (by norm_num) (by norm_num)] at h
  unfold offset correctionCost
  norm_num at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem old_interval : 21.34037 < oldCost 2.51 2.415 ∧ oldCost 2.51 2.415 < 21.34038 := by
  norm_num [oldCost]

theorem coeff_at_cutoff :
    10.95217 < packCoeff (offset 2.51 2.415) 0.08 ∧
    packCoeff (offset 2.51 2.415) 0.08 < 10.95218 ∧
    11.57118 < packCoeff (oldCost 2.51 2.415) 0.08 ∧
    packCoeff (oldCost 2.51 2.415) 0.08 < 11.57119 := by
  unfold packCoeff
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [new_interval.1,new_interval.2,
    old_interval.1,old_interval.2]

end Example
end Neumann
