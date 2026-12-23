module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3. Proofs assisted by OpenAI Codex.
public import LiBallTransform
public import LiMultiplierFlat

@[expose] public section

/-!
Separate the Jensen difference into the variance of the clipped field and a nonnegative tail
due to clipping before averaging.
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

/-- Half the mean squared difference between the clipped fields at two independent offsets in
the ball. -/
def Kv (h : R3 → ℝ) (a t : ℝ) (x : R3) :=
  1/2 * ∫ p : R3 × R3, (flat h t (x + (a*t) • p.1) - flat h t (x + (a*t) • p.2))^2
    ∂disk.prod disk

/-- Difference between the squared deficits obtained by clipping before and after averaging. -/
def Ktail (h : R3 → ℝ) (a t : ℝ) (x : R3) :=
  (1 - ∫ z, flat h t (x + (a*t) • z) ∂disk)^2 -
  (max (1 - ∫ z, t^3 * h (x+(a*t) • z) ∂disk) 0)^2

/-- The variance term is nonnegative because each pair contributes a square. -/
theorem Kv_nonneg (h : R3 → ℝ) (a t : ℝ) (x : R3) : 0 ≤ Kv h a t x :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

/-- A continuous real field is integrable against the normalized measure of the unit ball. -/
theorem disk_integrable {f : R3 → ℝ} (hf : Continuous f) : Integrable f disk := by
  have hvol : IntegrableOn f (Metric.ball (0 : R3) 1) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  rw [disk, Y.raw_space_eq, Measure.restrict_smul]
  exact hvol.smul_measure ENNReal.ofReal_ne_top

/-- Capping decreases the average and bounds it by one, for any real displacement and scale. -/
theorem Ktail_nonneg (hh : PositiveDensity h cap decay) (a t : ℝ) (x : R3) : 0 ≤ Ktail h a t x := by
  have hc := hh.smooth.continuous
  have hi : Integrable (fun z => flat h t (x + (a*t) • z)) disk :=
    disk_integrable (by unfold flat; fun_prop)
  have hm : Integrable (fun z => t^3 * h (x+(a*t) • z)) disk := disk_integrable (by fun_prop)
  have hl := integral_mono hi hm (fun _ => min_le_left _ _)
  have h1 := integral_mono hi (integrable_const (1:ℝ)) (fun _ => min_le_right _ _)
  rw [integral_const,probReal_univ,one_smul] at h1
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _)
    (max_le (sub_le_sub_left hl _) (sub_nonneg.mpr h1)) _)

end YongLi
