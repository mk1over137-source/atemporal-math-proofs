module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatBalanceDensity

@[expose] public section

/-! # Cubic moment control of the transition defect

A transition displacement consists of the Gaussian increment and
the deterministic drift. Enlarge the Gaussian variance by a factor
of two to absorb the cubic increment. -/

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h : ℝ} {x y : V}

/-- Coefficient in the cubic bound for the log ratio multiplied by displacement. -/
def heatCostFactor (m : ℝ) := (m/2 + m^2/4) * (2+m)^3

theorem heatLogBudget_cubic (hB : 0 < B) (hm : 0 ≤ m) (hh : 0 < h) (hh' : h ≤ 1)
    (x y : V) :
    heatLogBudget m h x y * ‖x-y‖ ≤
      heatCostFactor m * (‖heatDrift B (m*h) x - y‖^3 + h * Real.sqrt h * ‖x‖^3) := by
  let z := ‖heatDrift B (m*h) x - y‖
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
    have hb : ‖x - heatDrift B (m*h) x‖ ≤ m*v := by
      rw [heatDrift_force,sub_sub_cancel,norm_smul,Real.norm_of_nonneg hh.le]
      unfold v
      calc
        _ ≤ Real.sqrt h * (m*‖x‖) :=
          mul_le_mul hs (heatForce_bound hB hm _) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    refine (show ‖x-y‖ ≤ ‖x-heatDrift B (m*h) x‖ + ‖heatDrift B (m*h) x-y‖ from by
      simpa only [dist_eq_norm] using dist_triangle x (heatDrift B (m*h) x) y).trans ?_
    change ‖x-heatDrift B (m*h) x‖ + z ≤ _
    linarith only [hb,hwz,mul_le_mul_of_nonneg_left hwv hm]
  have hy : Real.sqrt h * ‖y‖ ≤ (2+m)*w := by
    have hu : ‖y‖ ≤ ‖x‖ + ‖x-y‖ :=
      by simpa [dist_eq_norm,norm_sub_rev,add_comm] using dist_triangle y x (0:V)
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
  calc
    _ ≤ (m/2+m^2/4)*((2+m)*w)^2 * ((2+m)*w) :=
      mul_le_mul hb hd' (norm_nonneg _) (by positivity)
    _ = heatCostFactor m * w^3 := by unfold heatCostFactor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw3 (by unfold heatCostFactor; positivity)


/-- Factor for bounding a cubic Gaussian moment by a kernel of twice the variance. -/
def heatInflate : ℝ := (24:ℝ)^3 * (2:ℝ) ^ ((Module.finrank ℝ V : ℝ)/2)

theorem heatInflate_pos : 0 < heatInflate := by unfold heatInflate; positivity

theorem heatDensity_third (hh : 0 < h) (z : ℝ) (hz : 0 ≤ z) :
    heatDensity h z * z^3 ≤ heatInflate * (h * Real.sqrt h) * heatDensity (2*h) z := by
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
  let d := (Module.finrank ℝ V : ℝ)/2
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

end Neumann
