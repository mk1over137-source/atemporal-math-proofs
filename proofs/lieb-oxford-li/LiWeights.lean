module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiOverlapGeometry
public import LiMassBudget

@[expose] public section

/-! The two continuous weights for tangent-ball estimates in §5.
At the origin differentiability of the density makes the quotient tend to zero.
The excess is used here before its cutoff at 3/4. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Integral of the rescaled density excess above `(17/10)^3` before the cutoff at `3/4`. -/
def uncapped (h : R3 → ℝ) (x : R3) :=
  ∫ u in ball (0:R3) 2, max (ratio h x u - ((17/5)/2)^3) 0 ∂ν

/-- The excess mass is nonnegative before clipping. -/
theorem uncapped_nonneg (h : R3 → ℝ) (x : R3) : 0 ≤ uncapped h x :=
  integral_nonneg (fun _ => le_max_right _ _)

/-- The rescaled density ratio is continuously differentiable. -/
theorem ratio_smooth (hh : PositiveDensity h cap decay) (x : R3) :
    ContDiff ℝ 1 (ratio h x) := by
  have hc : ContDiff ℝ 1 h := hh.smooth.of_le (by norm_num)
  unfold ratio
  simp_rw [div_eq_mul_inv]
  fun_prop

/-- The density ratio is one at the rescaled origin. -/
theorem ratio_zero (hh : PositiveDensity h cap decay) (x : R3) :
    ratio h x 0 = 1 := by simp [ratio, (hh.pos x).ne']

private theorem cont_weight {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 1)
    (hg : Continuous g) (hle : ∀ u, |g u| ≤ |f u - 1|) :
    Continuous (fun u => (g u)^2 / ‖u‖) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    obtain ⟨C,hC,hO⟩ := ((hf.differentiable one_ne_zero 0).isBigO_sub).exists_pos
    have ht : Tendsto (fun u : R3 => C^2 * ‖u‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun u : R3 => C^2 * ‖u‖) := by fun_prop
      simpa using hc.tendsto 0
    rw [ContinuousAt]
    simp only [norm_zero, div_zero]
    refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ ht
    filter_upwards [hO.bound] with x hx
    simp only [hf0, sub_zero, Real.norm_eq_abs] at hx
    have hb := (hle x).trans hx
    by_cases hz : x = 0
    · simp [hz]
    rw [div_le_iff₀ (norm_pos_iff.mpr hz)]
    nlinarith only [sq_le_sq.mpr (hb.trans (le_abs_self _))]
  exact (hg.continuousAt.pow 2).div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hu)


/-- Integrand for the one-sided deviation `Pdir`, including the reciprocal distance weight. -/
def dirWeight (e B : ℝ) (h : R3 → ℝ) (x u : R3) :=
  (max (e * (min (ratio h x u) (B^3/‖u‖^3) - 1)) 0)^2 / ‖u‖

/-- The directional weight is integrable on the ball defining `Pdir`. -/
theorem dirWeight_int (hh : PositiveDensity h cap decay) (x : R3) (e : ℝ)
    {B : ℝ} (hB : 0 ≤ B) : IntegrableOn (dirWeight e B h x) (ball (0:R3) B) ν := by
  have hi : IntegrableOn (fun u : R3 => ‖u‖⁻¹) (ball (0:R3) B) ν := by
    rw [IntegrableOn, Units.space, Measure.restrict_smul]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    simpa [IntegrableOn] using integrableOn_ball_inv_norm_sub 0 0 B
  have hm := (ratio_smooth hh x).continuous.measurable
  refine (hi.const_mul ((|e| * (cap / h x + 1))^2)).mono' ?_ (ae_of_all _ fun u => ?_)
  · unfold dirWeight
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have hlo : 0 ≤ min (ratio h x u) (B^3/‖u‖^3) :=
    le_min (div_nonneg (hh.pos _).le (hh.pos _).le) (by positivity)
  have hhi : min (ratio h x u) (B^3/‖u‖^3) ≤ cap / h x :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right (hh.bounded _) (hh.pos _).le)
  have hab : |min (ratio h x u) (B^3/‖u‖^3) - 1| ≤ cap / h x + 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold dirWeight
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv _ ‖u‖]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le
  · exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hab (abs_nonneg _))
  exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hab)

private theorem below_dir (hh : PositiveDensity h cap decay) (x : R3) (e : ℝ)
    {f : R3 → ℝ} {r B : ℝ} (hB : 0 ≤ B) (hr : r ≤ B)
    (hf : ∀ u ∈ ball (0:R3) r, f u ≥ 0)
    (hle : ∀ u ∈ ball (0:R3) r, u ≠ 0 →
      f u ≤ max (e * (min (ratio h x u) (B^3/‖u‖^3) - 1)) 0) :
    (∫ u in ball (0:R3) r, (f u)^2 / ‖u‖ ∂ν) ≤ Pdir e B h x := by
  have hi := dirWeight_int hh x e hB
  have hsub := ball_subset_ball (x := (0:R3)) hr
  refine le_trans ?_ (setIntegral_mono_set hi
    (ae_of_all _ fun u => div_nonneg (sq_nonneg _) (norm_nonneg _))
    (Eventually.of_forall hsub))
  refine integral_mono_of_nonneg (ae_of_all _ fun u => div_nonneg (sq_nonneg _) (norm_nonneg _))
    (hi.mono_set hsub) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
  by_cases hz : u = 0
  · simp [hz]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (hf u hu) (hle u hu hz) _) (norm_nonneg _)

/-- The actual re-centred density, with both directional error bounds. -/
def rescaledSite (hh : PositiveDensity h cap decay) (x : R3) :
    Neumann.YongLi.Overlap.Site (ratio h x) (positiveAmp h x)
      (√(Pdir (-1) (5/2) h x)) (uncapped h x) where
  smooth := ratio_smooth hh x
  pos u := div_pos (hh.pos _) (hh.pos x)
  posWt u := max (ratio h x u - 1 - max (ratio h x u - (17/10)^3) 0) 0 ^ 2 / ‖u‖
  negWt u := max (1 - ratio h x u) 0 ^ 2 / ‖u‖
  contP := by
    have hc := (ratio_smooth hh x).continuous
    refine cont_weight (ratio_smooth hh x) (ratio_zero hh x) (by fun_prop) ?_
    intro u
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (le_max_right _ _)).trans (le_abs_self _)) (abs_nonneg _)
  contN := by
    have hc := (ratio_smooth hh x).continuous
    refine cont_weight (ratio_smooth hh x) (ratio_zero hh x) (by fun_prop) ?_
    intro u
    rw [abs_of_nonneg (le_max_right _ _), abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)
  nnP u := by positivity
  nnN u := by positivity
  above u _ := by
    by_cases hz : u = 0
    · norm_num [hz, ratio_zero hh x]
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  below u := by
    by_cases hz : u = 0
    · norm_num [hz, ratio_zero hh x]
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  intP := by
    rw [positiveAmp, Real.sq_sqrt (pdir_nn _ _ _ _)]
    refine below_dir hh x _ (by norm_num) (by norm_num)
      (fun _ _ => le_max_right _ _) ?_
    intro u hu hz
    rw [mem_ball, dist_zero_right] at hu
    have hb : (17/10:ℝ)^3 ≤ (17/5)^3 / ‖u‖^3 := by
      rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) 3)]
      calc
        _ ≤ (17/10:ℝ)^3 * 2^3 := by gcongr
        _ = _ := by norm_num
    rw [one_mul]
    refine max_le_max ?_ le_rfl
    rw [sub_right_comm]
    refine sub_le_sub (le_min (sub_le_self _ (le_max_right _ _)) ?_) le_rfl
    refine le_trans ?_ hb
    linarith only [le_max_left (ratio h x u - (17/10)^3) 0]
  intN := by
    rw [Real.sq_sqrt (pdir_nn _ _ _ _)]
    refine below_dir hh x _ (by norm_num) le_rfl (fun _ _ => le_max_right _ _) ?_
    intro u _ _
    refine max_le_max ?_ le_rfl
    linarith only [min_le_left (ratio h x u) ((5/2)^3 / ‖u‖^3)]
  excess := by
    unfold uncapped
    rw [show (17/5:ℝ)/2 = 17/10 by norm_num]

end YongLi
