-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedForce
public import WeightedPair

@[expose] public section

/-! # Logarithmic imbalance and the cubic moment -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}
variable {ι : Type} [Fintype ι] (S : Shells ι) {h : ℝ}

-- Adapted from HeatBalanceDensity and HeatBalanceMoments in the Neumann companion.
theorem heatPair_pos (hh : 0 < h) (x y : Space n) : 0 < pair S.weight (drift S.force h) h x y := by
  unfold pair Shells.weight heatDensity
  positivity

private theorem pair_log (hh : 0 < h) (x y : Space n) :
    Real.log (pair S.weight (drift S.force h) h x y) = -S.V x
      - ‖y-x + h • S.force x‖^2 / (4*h)
      - Real.log ((Real.pi / (1/(4*h))) ^ ((Module.finrank ℝ (Space n) : ℝ)/2)) := by
  unfold pair Shells.weight heatDensity
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_exp,norm_sub_rev,drift,sub_sub_eq_add_sub,
    show y + h • S.force x - x = y-x+h • S.force x by abel]
  ring

theorem heatPair_log_ratio (hh : 0 < h) (x y : Space n) :
    Real.log (pair S.weight (drift S.force h) h x y / pair S.weight (drift S.force h) h y x) =
      S.V y - S.V x -
      ⟪y-x,S.force x + S.force y⟫_ℝ / 2 +
      h/4 * (‖S.force y‖^2-‖S.force x‖^2) := by
  rw [Real.log_div (heatPair_pos S hh _ _).ne' (heatPair_pos S hh _ _).ne',
    pair_log S hh,pair_log S hh,norm_add_sq_real,norm_add_sq_real,
    norm_smul,norm_smul,Real.norm_of_nonneg hh.le,real_inner_smul_right,
    real_inner_smul_right,← neg_sub y x,norm_neg,inner_neg_left,inner_add_right]
  field_simp
  ring

/-- Upper bound on the log ratio of the forward and reverse weighted densities. -/
def heatLogBudget (m h : ℝ) (x y : Space n) : ℝ :=
  m/2 * ‖y-x‖^2 + h/4 * m^2 * ‖y‖^2

theorem heatPair_log_upper (hh : 0 < h) (x y : Space n) :
    Real.log (pair S.weight (drift S.force h) h x y / pair S.weight (drift S.force h) h y x) ≤
      heatLogBudget S.A h x y := by
  rw [heatPair_log_ratio S hh,heatLogBudget]
  refine add_le_add (S.trapezoid x y) ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (S.force_bound y) 2)) (by positivity)

private theorem balance_one (hh : 0 < h) (x y : Space n) :
    pair S.weight (drift S.force h) h x y - pair S.weight (drift S.force h) h y x ≤
      pair S.weight (drift S.force h) h x y * heatLogBudget S.A h x y := by
  have ha := heatPair_pos S hh x y
  have hb := heatPair_pos S hh y x
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [← inv_div,Real.log_inv,inv_div] at hl
  have hu := heatPair_log_upper S hh x y
  rw [← div_le_iff₀' ha,sub_div,div_self ha.ne']
  linarith only [hl,hu]

theorem heatPair_defect (hh : 0 < h) (x y : Space n) :
    |pair S.weight (drift S.force h) h x y - pair S.weight (drift S.force h) h y x| ≤
    pair S.weight (drift S.force h) h x y * heatLogBudget S.A h x y +
    pair S.weight (drift S.force h) h y x * heatLogBudget S.A h y x := by
  have hm := S.A_nn
  have hp (u v : Space n) : 0 ≤ pair S.weight (drift S.force h) h u v *
      heatLogBudget S.A h u v := by
    exact mul_nonneg (heatPair_pos S hh _ _).le (by unfold heatLogBudget; positivity)
  rw [abs_le,neg_le,neg_sub]
  exact ⟨(balance_one S hh y x).trans (le_add_of_nonneg_left (hp _ _)),
    (balance_one S hh x y).trans (le_add_of_nonneg_right (hp _ _))⟩

/-- Coefficient in the cubic bound for the log ratio multiplied by displacement. -/
def heatCostFactor (m : ℝ) := (m/2 + m^2/4) * (2+m)^3

theorem heatLogBudget_cubic (hh : 0 < h) (hh' : h ≤ 1)
    (x y : Space n) :
    heatLogBudget S.A h x y * ‖x-y‖ ≤
      heatCostFactor S.A * (‖drift S.force h x - y‖^3 + h * Real.sqrt h * ‖x‖^3) := by
  let m := S.A
  have hm : 0 ≤ m := S.A_nn
  let z := ‖drift S.force h x - y‖
  let v := Real.sqrt h * ‖x‖
  let w := max z v
  have hz : 0 ≤ z := norm_nonneg _
  have hv : 0 ≤ v := by unfold v; positivity
  have hw : 0 ≤ w := hz.trans (le_max_left _ _)
  have hwz : z ≤ w := le_max_left _ _
  have hwv : v ≤ w := le_max_right _ _
  have h₁ : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh'
  have hs : h ≤ Real.sqrt h := by nlinarith [Real.sq_sqrt hh.le,Real.sqrt_nonneg h]
  have hd : ‖x-y‖ ≤ (1+m)*w := by
    have hb : ‖x - drift S.force h x‖ ≤ m*v := by
      rw [drift,sub_sub_cancel,norm_smul,Real.norm_of_nonneg hh.le]
      unfold v
      calc
        _ ≤ Real.sqrt h * (m*‖x‖) :=
          mul_le_mul hs (S.force_bound _) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    refine (show ‖x-y‖ ≤ ‖x-drift S.force h x‖ + ‖drift S.force h x-y‖ from by
      simpa only [dist_eq_norm] using dist_triangle x (drift S.force h x) y).trans ?_
    change ‖x-drift S.force h x‖ + z ≤ _
    linarith only [hb,hwz,mul_le_mul_of_nonneg_left hwv hm]
  have hy : Real.sqrt h * ‖y‖ ≤ (2+m)*w := by
    have hu : ‖y‖ ≤ ‖x‖ + ‖x-y‖ :=
      by simpa [dist_eq_norm,norm_sub_rev,add_comm] using dist_triangle y x (0:Space n)
    calc
      _ ≤ Real.sqrt h * (‖x‖ + ‖x-y‖) := by gcongr
      _ = v + Real.sqrt h * ‖x-y‖ := by rw [mul_add]
      _ ≤ w + 1*((1+m)*w) := by gcongr
      _ = _ := by ring
  have hd' : ‖x-y‖ ≤ (2+m)*w := by linarith only [hd,hw]
  have hb : heatLogBudget m h x y ≤ (m/2+m^2/4)*((2+m)*w)^2 := by
    rw [heatLogBudget,norm_sub_rev,add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hd' 2) (by positivity)) ?_
    have ht := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hy 2) (show 0 ≤ m^2/4 by positivity)
    rw [mul_pow,Real.sq_sqrt hh.le] at ht
    linarith only [ht]
  have hw3 : w^3 ≤ z^3 + v^3 := by
    unfold w
    rcases le_total z v with k|k
    · rw [max_eq_right k]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left k]; exact le_add_of_nonneg_right (by positivity)
  have hv3 : v^3 = h * Real.sqrt h * ‖x‖^3 := by
    unfold v
    rw [mul_pow,pow_succ (Real.sqrt h) 2,Real.sq_sqrt hh.le]
  rw [hv3] at hw3
  change heatLogBudget m h x y * _ ≤ heatCostFactor m * _
  calc
    _ ≤ (m/2+m^2/4)*((2+m)*w)^2 * ((2+m)*w) :=
      mul_le_mul hb hd' (norm_nonneg _) (by positivity)
    _ = heatCostFactor m * w^3 := by unfold heatCostFactor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw3 (by unfold heatCostFactor; positivity)


/-- Factor for bounding a cubic Gaussian moment by a kernel of twice the variance. -/
def heatInflate (n : ℕ) : ℝ := (24:ℝ)^3 * (2:ℝ) ^ ((Module.finrank ℝ (Space n) : ℝ)/2)

theorem heatInflate_pos (n : ℕ) : 0 < heatInflate n := by unfold heatInflate; positivity

theorem heatDensity_third (hh : 0 < h) (z : ℝ) (hz : 0 ≤ z) :
    heatDensity n h z * z^3 ≤ heatInflate n * (h * Real.sqrt h) * heatDensity n (2*h) z := by
  let a := z / Real.sqrt h
  have ht : a^2 = z^2 / h := by unfold a; rw [div_pow,Real.sq_sqrt hh.le]
  have hu : a ≤ 24 * Real.exp (a^2/24) := by
    nlinarith only [Real.add_one_le_exp (a^2/24),sq_nonneg (a-1)]
  have hk := pow_le_pow_left₀ (show 0 ≤ a by unfold a; positivity) hu 3
  rw [mul_pow,← Real.exp_natCast_mul,ht] at hk
  have ha : a^3 = z^3 / (h * Real.sqrt h) := by
    unfold a
    rw [div_pow,pow_succ (Real.sqrt h) 2,Real.sq_sqrt hh.le]
  rw [ha,div_le_iff₀ (by positivity)] at hk
  have h₁ : Real.pi / (1/(4*(2*h))) = 2 * (Real.pi / (1/(4*h))) := by
    field_simp
  unfold heatDensity heatInflate
  rw [h₁,Real.mul_rpow (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans ?_
  apply le_of_eq
  have he : Real.exp (-(1/(4*h))*z^2) *
      Real.exp ((↑(3:ℕ):ℝ) * (z^2 / h / 24)) =
      Real.exp (-(1/(4*(2*h)))*z^2) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [← he]
  field_simp

end Weighted
