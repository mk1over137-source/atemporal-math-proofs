module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3. Proofs assisted by OpenAI Codex.
public import LiJensenBase

@[expose] public section

/-!
The variance and tail kernels remain measurable under joint variation of scale and center.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay : ℝ}

variable {α : Type*} [MeasurableSpace α] {a t : α → ℝ} {x : α → R3}

/-- Compose the pair-difference kernel with measurable scale and center parameters. -/
theorem Kv_measurable (hh : PositiveDensity h cap decay)
    (ha : Measurable a) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun p => Kv h (a p) (t p) (x p)) := by
  have hm := hh.smooth.continuous.measurable
  unfold Kv
  apply Measurable.const_mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry flat
  fun_prop

/-- The squared deficits of the raw and clipped averages vary measurably with the parameters. -/
theorem Ktail_measurable (hh : PositiveDensity h cap decay)
    (ha : Measurable a) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun p => Ktail h (a p) (t p) (x p)) := by
  have hm := hh.smooth.continuous.measurable
  have h1 : Measurable (fun p => ∫ z, flat h (t p) (x p+(a p*t p) • z) ∂disk) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry flat
    fun_prop
  have h2 : Measurable (fun p => ∫ z, (t p)^3 * h (x p+(a p*t p) • z) ∂disk) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  exact ((measurable_const.sub h1).pow_const 2).sub
    (((measurable_const.sub h2).max measurable_const).pow_const 2)

end YongLi
