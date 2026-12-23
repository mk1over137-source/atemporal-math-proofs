module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatBalance
public import HeatIteration

@[expose] public section

/-! # Pointwise imbalance for the weighted Gaussian transition -/

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h : ℝ} {x y : V}

/-- Gaussian transition density from `x` to `y` weighted at the starting point. -/
def heatPair (B m h : ℝ) (x y : V) :=
  heatWeight B m ‖x‖ * heatDensity h ‖heatDrift B (m*h) x - y‖

theorem heatPair_pos (hh : 0 < h) (B m : ℝ) (x y : V) : 0 < heatPair B m h x y := by
  unfold heatPair heatWeight heatDensity
  positivity

private theorem pair_log (hh : 0 < h) (B m : ℝ) (x y : V) :
    Real.log (heatPair B m h x y) = -heatPotential B m x
      - ‖y-x + h • heatForce B m x‖^2 / (4*h)
      - Real.log ((Real.pi / (1/(4*h))) ^ ((Module.finrank ℝ V : ℝ)/2)) := by
  unfold heatPair heatWeight heatDensity heatPotential
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_exp,norm_sub_rev,heatDrift_force,sub_sub_eq_add_sub,
    show y + h • heatForce B m x - x = y-x+h • heatForce B m x by abel]
  ring

theorem heatPair_log_ratio (hh : 0 < h) (B m : ℝ) (x y : V) :
    Real.log (heatPair B m h x y / heatPair B m h y x) =
      heatPotential B m y - heatPotential B m x -
      ⟪y-x,heatForce B m x + heatForce B m y⟫_ℝ / 2 +
      h/4 * (‖heatForce B m y‖^2-‖heatForce B m x‖^2) := by
  rw [Real.log_div (heatPair_pos hh _ _ _ _).ne' (heatPair_pos hh _ _ _ _).ne',
    pair_log hh,pair_log hh,norm_add_sq_real,norm_add_sq_real,
    norm_smul,norm_smul,Real.norm_of_nonneg hh.le,real_inner_smul_right,
    real_inner_smul_right,← neg_sub y x,norm_neg,inner_neg_left,inner_add_right]
  field_simp
  ring

/-- Upper bound on the log ratio of the forward and reverse weighted densities. -/
def heatLogBudget (m h : ℝ) (x y : V) : ℝ :=
  m/2 * ‖y-x‖^2 + h/4 * m^2 * ‖y‖^2

theorem heatPair_log_upper (hB : 0 < B) (hm : 0 ≤ m) (hh : 0 < h) (x y : V) :
    Real.log (heatPair B m h x y / heatPair B m h y x) ≤ heatLogBudget m h x y := by
  rw [heatPair_log_ratio hh,heatLogBudget]
  refine add_le_add (heatPotential_trapezoid hB hm x y) ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (heatForce_bound hB hm y) 2)) (by positivity)

theorem heatPair_abs_log (hB : 0 < B) (hm : 0 ≤ m) (hh : 0 < h) (x y : V) :
    |Real.log (heatPair B m h x y / heatPair B m h y x)| ≤
      m/2 * ‖y-x‖^2 + h/4 * m^2 * (‖x‖^2 + ‖y‖^2) := by
  rw [abs_le,neg_le]
  constructor
  · rw [← Real.log_inv,inv_div]
    refine (heatPair_log_upper hB hm hh y x).trans ?_
    rw [heatLogBudget,norm_sub_rev]
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine (heatPair_log_upper hB hm hh x y).trans ?_
    rw [heatLogBudget]
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem balance_one (hB : 0 < B) (hm : 0 ≤ m) (hh : 0 < h) (x y : V) :
    heatPair B m h x y - heatPair B m h y x ≤ heatPair B m h x y * heatLogBudget m h x y := by
  have ha := heatPair_pos hh B m x y
  have hb := heatPair_pos hh B m y x
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [← inv_div,Real.log_inv,inv_div] at hl
  have hu := heatPair_log_upper hB hm hh x y
  rw [← div_le_iff₀' ha,sub_div,div_self ha.ne']
  linarith only [hl,hu]

theorem heatPair_defect (hB : 0 < B) (hm : 0 ≤ m) (hh : 0 < h) (x y : V) :
    |heatPair B m h x y - heatPair B m h y x| ≤
    heatPair B m h x y * heatLogBudget m h x y +
    heatPair B m h y x * heatLogBudget m h y x := by
  have hp (u v : V) : 0 ≤ heatPair B m h u v * heatLogBudget m h u v := by
    exact mul_nonneg (heatPair_pos hh _ _ _ _).le (by unfold heatLogBudget; positivity)
  rw [abs_le,neg_le,neg_sub]
  exact ⟨(balance_one hB hm hh y x).trans (le_add_of_nonneg_left (hp _ _)),
    (balance_one hB hm hh x y).trans (le_add_of_nonneg_right (hp _ _))⟩

end Neumann
