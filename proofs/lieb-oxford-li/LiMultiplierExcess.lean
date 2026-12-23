module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierCap

@[expose] public section

/-! Proportional clipping of the mass above the high-density cutoff.
Averaging over translated balls costs at most its total mass, and
integrating those averages captures the exact lens fraction. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
open LiMass.Grid
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Continuity on the compact closed ball gives integrability on the open ball. -/
theorem local_integrable {f : R3 → ℝ} (hf : Continuous f) (x : R3) (r : ℝ) :
    IntegrableOn f (ball x r) ν := by
  rw [IntegrableOn,Y.raw_space_eq,Measure.restrict_smul]
  exact ((hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
    Metric.ball_subset_closedBall).smul_measure ENNReal.ofReal_ne_top

/-- Distribute the capped excess proportionally over the part above the cutoff in the ball of
radius two. -/
def source (h : R3 → ℝ) (x : R3) := (ball (0:R3) 2).indicator (fun u =>
    excess h x / uncapped h x * max (ratio h x u - (B/2)^3) 0)

/-- The redistributed mass density is nonnegative. -/
theorem source_nonneg (h : R3 → ℝ) (x u : R3) : 0 ≤ source h x u :=
  indicator_nonneg (fun _ _ => mul_nonneg
    (div_nonneg (mass_excess_nn _ _) (uncapped_nonneg _ _)) (le_max_right _ _)) _

/-- The redistributed density is bounded by the original positive excess over the cutoff. -/
theorem source_le (h : R3 → ℝ) (x u : R3) :
    source h x u ≤ max (ratio h x u - (B/2)^3) 0 := by
  unfold source
  by_cases hu : u ∈ ball (0:R3) 2
  · rw [indicator_of_mem hu]
    refine mul_le_of_le_one_left (le_max_right _ _) ?_
    rcases (uncapped_nonneg h x).eq_or_lt with hz|hp
    · rw [← hz,div_zero]; norm_num
    exact (div_le_one hp).mpr (min_le_right _ _)
  rw [indicator_of_notMem hu]
  exact le_max_right _ _

/-- The source integrates to the capped excess at the site. -/
theorem source_total (h : R3 → ℝ) (x : R3) : (∫ u, source h x u ∂ν) = excess h x := by
  rw [source,integral_indicator measurableSet_ball,integral_const_mul]
  change excess h x / uncapped h x * uncapped h x = _
  by_cases he : uncapped h x = 0
  · have hi : excess h x ≤ uncapped h x := min_le_right _ _
    rw [he,mul_zero]
    linarith [mass_excess_nn h x]
  exact div_mul_cancel₀ _ he

/-- The source of a positive trial density is spatially integrable. -/
theorem source_integrable (hh : PositiveDensity h cap decay) (x : R3) :
    Integrable (source h x) ν := by
  rw [source,integrable_indicator_iff measurableSet_ball]
  have hm := (ratio_smooth hh x).continuous
  exact local_integrable (by fun_prop) _ _

/-- Source mass in the translated trial ball. -/
def siteMass (h : R3 → ℝ) (x : R3) (θ a : ℝ) (y : R3) :=
  ∫ u in ball y (a*θ), source h x u ∂ν

/-- Any trial ball captures at most the total capped excess of three quarters. -/
theorem siteMass_range (hh : PositiveDensity h cap decay) (x : R3) (θ a : ℝ) (y : R3) :
    siteMass h x θ a y ∈ Icc (0:ℝ) (3/4) := by
  refine ⟨integral_nonneg (source_nonneg _ _),?_⟩
  unfold siteMass
  refine (setIntegral_le_integral (source_integrable hh x)
    (ae_of_all _ (source_nonneg h x))).trans ?_
  rw [source_total]
  exact min_le_left _ _

/-- Integrating over admissible centers captures at least the cap fraction times the ball
volume and total excess. -/
theorem siteMass_integral (hh : PositiveDensity h cap decay) (x : R3) {θ a : ℝ}
    (ht : θ ∈ Icc (2/B) 1) (ha : a ∈ Icc (9/50:ℝ) (4/7)) :
    IntegrableOn (siteMass h x θ a) (ball 0 ((B-a)*θ)) ν ∧
    (a*θ)^3 * LiMass.Grid.cap θ a * excess h x ≤
       ∫ y in ball (0:R3) ((B-a)*θ), siteMass h x θ a y ∂ν := by
  let U := ball (0:R3) ((B-a)*θ)
  let D := fun (y u : R3) => (ball y (a*θ)).indicator (source h x) u
  have : SFinite ν := by unfold Units.space; infer_instance
  have : IsFiniteMeasure (raw.space.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (raw_ball_finite _ _)⟩
  have hi : Integrable (Function.uncurry D) ((raw.space.restrict U).prod ν) := by
    have hM : MeasurableSet {p : R3 × R3 | dist p.2 p.1 < a*θ} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact ((source_integrable hh x).comp_snd (raw.space.restrict U)).indicator hM
  have he : siteMass h x θ a = fun y => ∫ u, D y u ∂ν := by
    ext y
    unfold D
    rw [siteMass, integral_indicator measurableSet_ball]
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi, ← source_total h x, ← integral_const_mul]
  refine integral_mono ((source_integrable hh x).const_mul _) hi.integral_prod_right ?_
  intro u
  change _ ≤ ∫ y in U, D y u ∂ν
  have hd : (fun y => D y u) = (ball u (a*θ)).indicator (fun _ => source h x u) := by
    ext y
    simp only [D,indicator,mem_ball,dist_comm u y]
  rw [hd,setIntegral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  by_cases hu : u ∈ ball (0:R3) 2
  · exact mul_le_mul_of_nonneg_right (spatial_cap u (mem_ball_zero_iff.mp hu).le ht ha)
      (source_nonneg _ _ _)
  simp only [source,indicator_of_notMem hu,mul_zero,le_refl]

end YongLi
