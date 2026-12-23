module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatOptimal
public import HeatCostBase
public import HeatBalanceIntegral

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)
variable {B m h a r t s : ℝ} {e x y : V} {u v : V → ℝ}

variable {l : ℝ}

private theorem heat_abs {s x y : ℝ} (hx : x ∈ Icc 0 s) (hy : y ∈ Icc 0 s) :
    |x-y| ≤ s := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

private theorem heat_ob_bound (r t : ℝ) (e : V) (x : V) (hu : u x ∈ Icc 0 s) :
    heatObstacle s r t e x (u x) ≤ 2*s^2 := by
  have hp : 0 ≤ s := hu.1.trans hu.2
  have h₁ : max 0 (s-‖x-r • e‖-u x) ≤ s :=
    max_le hp (by linarith [norm_nonneg (x-r • e),hu.1])
  have h₂ : max 0 (u x-‖x+t • e‖) ≤ s :=
    max_le hp ((sub_le_self _ (norm_nonneg _)).trans hu.2)
  unfold heatObstacle
  rw [two_mul]
  exact add_le_add (pow_le_pow_left₀ (le_max_left ..) h₁ _) (pow_le_pow_left₀ (le_max_left ..) h₂ _)

theorem heatIntegrand_int (hB : 0 < B) (hm : 0 < m) (hh : 0 < h) (ha : 0 ≤ a)
    (hc : Continuous u) (hu : ∀ x, u x ∈ Icc 0 s) (r t : ℝ) (e : V) :
    Integrable (heatIntegrand B m h a r t s e u) μ₂ := by
  have hp := heatPair_cont hB m h
  have hf : Continuous (heatIntegrand B m h a r t s e u) := by
    unfold heatIntegrand
    refine hp.mul ?_
    unfold heatObstacle
    fun_prop
  refine ((heatPair_integral hB hm hh).1.mul_const (s^2 + 2*a*(2*s^2))).mono'
    hf.aestronglyMeasurable ?_
  filter_upwards with z
  have hn := (heatPair_pos hh B m z.1 z.2).le
  unfold heatIntegrand
  rw [Real.norm_of_nonneg (mul_nonneg hn (by unfold heatObstacle; positivity))]
  apply mul_le_mul_of_nonneg_left _ hn
  apply add_le_add _ (mul_le_mul_of_nonneg_left (heat_ob_bound r t e z.1 (hu _)) (by positivity))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (heat_abs (hu z.1) (hu z.2)) 2

theorem heatRow_int (hB : 0 < B) (hm : 0 < m) (hh : 0 < h)
    (hu : HeatTrial r t s e u) (hc : Continuous v) (hv : ∀ x, v x ∈ Icc 0 s) :
    Integrable (heatRow B m h u v) μ₂ := by
  have hd : Continuous (heatDrift B (m*h)) := by
    have hp := (heatProj_lipschitz hB).continuous
    unfold heatDrift
    fun_prop
  have ha : Continuous (heatEval B m h u) := (hu.average hh).lip.continuous.comp hd
  have hp := heatPair_cont hB m h
  have hf : Continuous (heatRow B m h u v) :=
    (hp.mul ((ha.comp continuous_fst).sub (hu.lip.continuous.comp continuous_snd))).mul
      ((hc.comp continuous_fst).sub (hu.lip.continuous.comp continuous_fst))
  refine ((heatPair_integral hB hm hh).1.mul_const (s*s)).mono' hf.aestronglyMeasurable ?_
  filter_upwards with z
  unfold heatRow
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (heatPair_pos hh _ _ _ _).le,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (heatPair_pos hh _ _ _ _).le
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul (heat_abs ((hu.average hh).bounds (heatDrift B (m*h) z.1)) (hu.bounds _))
    (heat_abs (hv _) (hu.bounds _)) (abs_nonneg _) ((hv 0).1.trans (hv 0).2)

end Neumann
