module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiMultiplierCap
public import LiSpectralOscillation

@[expose] public section

/-!
Integrate the spatially averaged tail cost over all centers. The volume of the averaging ball
cancels the extra denominator.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

open LiMass.Grid
variable {h : R3 → ℝ} {C D : ℝ}
local notation "α₀" => (Ioo (0:ℝ) (4/7))
local notation "θs" => (Ioo (2/B) (1:ℝ))
local notation "as₀" => (Ioo (9/50:ℝ) (4/7))

/-- Weighted tail kernel integrated over a ball at a fixed center and scale. -/
def wide (h : R3 → ℝ) (a t : ℝ) (x : R3) : ℝ≥0∞ :=
  ∫⁻ y in ball x ((B-a)*t), ENNReal.ofReal ((1-a^4)/(2*t^8*(B-a)^3)*Ktail h a t y) ∂ν

/-- Extend the ball integral to all space with a distance cutoff. -/
theorem wide_indicator (h : R3 → ℝ) (a t : ℝ) (x : R3) :
    wide h a t x = ∫⁻ y, if dist y x < (B-a)*t then
      ENNReal.ofReal ((1-a^4)/(2*t^8*(B-a)^3)*Ktail h a t y) else 0 ∂ν := by
  rw [wide,← lintegral_indicator measurableSet_ball]
  simp only [indicator,mem_ball]

/-- The ball average varies measurably with the center and scale parameters. -/
theorem wide_meas (hh : PositiveDensity h C D) {α : Type*} [MeasurableSpace α]
    {a t : α → ℝ} {x : α → R3} (ha : Measurable a) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun p => wide h (a p) (t p) (x p)) := by
  simp_rw [wide_indicator]
  apply Measurable.lintegral_prod_right
  have hm := Ktail_measurable hh (ha.comp (measurable_fst (β:=R3)))
    (ht.comp measurable_fst) measurable_snd
  unfold Function.uncurry
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
  exact (Measurable.mul (by fun_prop) hm).ennreal_ofReal

/-- Integrating over the centers restores the weighted tail kernel at fixed parameters. -/
theorem wide_integral (hh : PositiveDensity h C D) {a t : ℝ} (ha : a ∈ α₀) (ht : 0 < t) :
    (∫⁻ x, wide h a t x ∂ν) =
      ∫⁻ y, ENNReal.ofReal (Ktail h a t y / t^5 * (1-a^4) / 2) ∂ν := by
  have hp : 0 < B-a := by unfold B; linarith [ha.2]
  have hm := Ktail_measurable hh (a:=fun _ : R3 => a) (t:=fun _ => t)
    (x:=fun p => p) measurable_const measurable_const measurable_id
  simp_rw [wide_indicator]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
    simp_rw [dist_comm y]
    let F := ENNReal.ofReal ((1-a^4)/(2*t^8*(B-a)^3)*Ktail h a t y)
    change (∫⁻ x, (ball y ((B-a)*t)).indicator (fun _ => F) x ∂ν) = _
    rw [lintegral_indicator measurableSet_ball,setLIntegral_const,
      ← ENNReal.ofReal_toReal (raw_ball_finite y ((B-a)*t)),
      ← Measure.real,raw_ball y (mul_pos hp ht).le,mul_comm]
    unfold F
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · unfold Function.uncurry
    apply Measurable.aemeasurable
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      ((measurable_const.mul (hm.comp measurable_snd)).ennreal_ofReal) measurable_const

/-- The triple integral of the ball averages equals the total weighted tail cost. -/
theorem wide_cost (hh : PositiveDensity h C D) :
    (∫⁻ x, ∫⁻ a in α₀, ∫⁻ t in Ioi (0:ℝ), wide h a t x ∂volume ∂volume ∂ν)
      = weightedCost Ktail h := by
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    rw [lintegral_lintegral_swap]
    · exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
        (fun _ ht => wide_integral hh ha ht))
    exact (wide_meas hh measurable_const measurable_snd measurable_fst).aemeasurable
  apply Measurable.aemeasurable
  apply Measurable.lintegral_prod_right
  exact wide_meas hh (measurable_snd.comp measurable_fst) measurable_snd
    (measurable_fst.comp measurable_fst)

end YongLi
