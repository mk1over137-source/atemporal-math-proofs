module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatCostEq

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)
variable {B m h a r t s : ℝ} {e x y : V} {u v : V → ℝ}

variable {l b : ℝ}

theorem heatCost_optimal (hB : 0 < B) (hm : 0 < m) (hh : 0 < h) (hh' : h ≤ 1)
    (hl : 0 ≤ l) (he : ‖e‖ = 1) (hst : s ≤ r + t)
    (hu : heatStep B (m * h) h (h * l) r t s e u = u) (hu' : HeatTrial r t s e u)
    (hc : Continuous v) (hv : ∀ x, v x ∈ Icc 0 s) :
    heatCost B m h l s r t e u ≤ heatCost B m h l s r t e v +
      s*heatBalanceConstant B m*Real.sqrt h := by
  have ha := mul_nonneg hh.le hl
  obtain ⟨hd,hdef⟩ := heatBalance_integral hB hm hh hh'
  have hi := heat_optimality ha he hst hu hh hu' hv
    (heatIntegrand_int hB hm hh ha hu'.lip.continuous hu'.bounds r t e)
    (heatIntegrand_int hB hm hh ha hc hv r t e) (heatRow_int hB hm hh hu' hc hv) hd
  rw [heatJ_eq hB hm hh hl hu'.lip.continuous hu'.bounds,
    heatJ_eq hB hm hh hl hc hv] at hi
  have hs := (hv 0).1.trans (hv 0).2
  have hd' : (∫ z, heatDefect B m h z ∂μ₂) ≤ heatBalanceConstant B m * (h * Real.sqrt h) := hdef
  apply le_of_mul_le_mul_left _ (show 0 < 2*h by positivity)
  linarith only [hi,mul_le_mul_of_nonneg_left hd' hs]

theorem heatPenalty_zero (B m : ℝ) (hf : LipschitzWith 1 u)
    (hp : u (r • e) = s) (hq : u ((-t) • e) = 0) : heatPenalty B m s r t e u = 0 := by
  have hx (x : V) : heatObstacle s r t e x (u x) = 0 := by
    have h₁ := hf.dist_le_mul x (r • e)
    have h₂ := hf.dist_le_mul x ((-t) • e)
    rw [hp,Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm] at h₁
    rw [hq,Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,neg_smul,sub_neg_eq_add] at h₂
    rw [heatObstacle,max_eq_left (by linarith [(abs_le.mp h₁).1] : s-‖x-r • e‖-u x ≤ 0),
      max_eq_left (by linarith [(abs_le.mp h₂).2] : u x-‖x+t • e‖ ≤ 0)]
    norm_num
  simp [heatPenalty,hx]

theorem heatCost_nonneg (B m : ℝ) (hh : 0 < h) (hl : 0 ≤ l)
    (r t s : ℝ) (e : V) (u : V → ℝ) :
    0 ≤ heatDir B m h u ∧ 0 ≤ l * heatPenalty B m s r t e u := by
  constructor
  · apply integral_nonneg
    intro x
    exact mul_nonneg (heatWeight_nonneg ..)
      (div_nonneg (integral_nonneg fun y => mul_nonneg (heatDensity_nonneg hh _)
      (sq_nonneg _)) (by positivity))
  · exact mul_nonneg hl (integral_nonneg fun _ =>
      mul_nonneg (heatWeight_nonneg ..) (by unfold heatObstacle; positivity))

end Neumann
