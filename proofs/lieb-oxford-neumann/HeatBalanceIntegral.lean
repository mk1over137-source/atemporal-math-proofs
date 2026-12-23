module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatBalanceMajor
public import HeatBalanceWeight

@[expose] public section

/-! # Integrated imbalance for the actual drifted Gaussian transition

The coefficient is independent of the step size, the pole positions,
the obstacles and the penalty multiplier. -/

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h : ℝ} {x y : V}

local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)

/-- Coefficient of `h * Real.sqrt h` in the integrated bound on asymmetry. -/
def heatBalanceConstant (B m : ℝ) :=
  2 * heatCostFactor m * (heatInflate * (∫ x : V, heatWeight B m ‖x‖) +
    (∫ x : V, heatWeight B m ‖x‖ * ‖x‖^3))

theorem heatPair_integral (hB : 0 < B) (hm : 0 < m) (hh : 0 < h) :
    Integrable (fun p : V × V => heatPair B m h p.1 p.2) μ₂ ∧
    (∫ p, heatPair B m h p.1 p.2 ∂μ₂) = ∫ x : V, heatWeight B m ‖x‖ :=
  heatTransfer_integral (θ := m*h) hB hh (heatWeight_continuous _ _)
    (fun _ => heatWeight_nonneg _ _ _) (heatWeight_moments hB hm).1

theorem heatPair_cont (hB : 0 < B) (m h : ℝ) :
    Continuous (fun p : V × V => heatPair B m h p.1 p.2) := by
  have hd : Continuous (heatDrift B (m*h)) := by
    have hp := (heatProj_lipschitz hB).continuous
    unfold heatDrift
    fun_prop
  unfold heatPair heatWeight heatDensity
  fun_prop

theorem heatBalance_integral (hB : 0 < B) (hm : 0 < m) (hh : 0 < h) (hh' : h ≤ 1) :
    Integrable (fun p : V × V =>
      |heatPair B m h p.1 p.2 - heatPair B m h p.2 p.1| * ‖p.1-p.2‖) μ₂ ∧
    (∫ p, |heatPair B m h p.1 p.2 - heatPair B m h p.2 p.1| * ‖p.1-p.2‖ ∂μ₂) ≤
      heatBalanceConstant B m * (h * Real.sqrt h) := by
  obtain ⟨hi,hj⟩ := heatWeight_moments hB hm
  have hc := heatWeight_continuous B m
  have hx : Continuous (fun x : V => heatWeight B m ‖x‖ * ‖x‖^3) :=
    hc.mul (continuous_norm.pow 3)
  obtain ⟨hi₁,he₁⟩ := heatTransfer_integral (θ := m*h) hB
    (show 0 < 2*h by positivity) hc (fun _ => heatWeight_nonneg _ _ _) hi
  obtain ⟨hi₂,he₂⟩ := heatTransfer_integral (θ := m*h) hB hh hx
    (fun _ => mul_nonneg (heatWeight_nonneg _ _ _) (by positivity)) hj
  have hM : Integrable (heatMajor B m h) μ₂ := (hi₁.const_mul heatInflate).add hi₂
  let K := h * Real.sqrt h * heatCostFactor m
  let G : V × V → ℝ := fun p => |heatPair B m h p.1 p.2 - heatPair B m h p.2 p.1| * ‖p.1-p.2‖
  have hG : Continuous G := by
    have hp := heatPair_cont hB m h
    exact (hp.sub (hp.comp continuous_swap)).abs.mul (continuous_fst.sub continuous_snd).norm
  have hJ : Integrable (fun p => K * (heatMajor B m h p + heatMajor B m h p.swap)) μ₂ :=
    (hM.add hM.swap).const_mul K
  have hD : Integrable G μ₂ := by
    apply hJ.mono' hG.aestronglyMeasurable
    refine .of_forall fun p => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ G p by unfold G; positivity)]
    exact heatMajor_defect hB hm.le hh hh' _ _
  refine ⟨hD,(integral_mono hD hJ (fun p => heatMajor_defect hB hm.le hh hh' _ _)).trans ?_⟩
  rw [integral_const_mul,integral_add hM
    (show Integrable (fun p : V × V => heatMajor B m h p.swap) μ₂ from hM.swap),integral_prod_swap]
  have hmass : (∫ p, heatMajor B m h p ∂μ₂) =
      heatInflate * (∫ x : V, heatWeight B m ‖x‖) + (∫ x : V, heatWeight B m ‖x‖ * ‖x‖^3) := by
    unfold heatMajor
    rw [integral_add (hi₁.const_mul heatInflate) hi₂,integral_const_mul,he₁,he₂]
  rw [hmass,heatBalanceConstant]
  unfold K
  exact le_of_eq (by ring)

end Neumann
