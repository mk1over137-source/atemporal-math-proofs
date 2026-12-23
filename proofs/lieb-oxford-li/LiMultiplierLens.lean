module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierTrial

@[expose] public section

/-! Unequal radii. A section at displacement d in [0,2] contains
the corresponding section at displacement 2 by convexity. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
open LiMass.Grid
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Smaller squared cross-sectional radius for balls with center separation two, extended by
the same formula outside the overlap. -/
def zone (u v t : ℝ) := min (u^2 - (t - 2)^2) (v^2 - t^2)

/-- Moving the centers closer cannot decrease this minimum when the larger ball moves toward
the smaller one. -/
theorem zone_mono {u v d : ℝ} (hu : v ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hd' : d ≤ 2) (t : ℝ) :
    zone u v t ≤ min (u^2 - (t-d)^2) (v^2 - t^2) := by
  unfold zone
  apply le_min _ (min_le_right _ _)
  by_cases h : 2*t ≤ 2+d
  · refine (min_le_left _ _).trans ?_
    nlinarith
  refine (min_le_right _ _).trans ?_
  nlinarith

private theorem arc_int (r c x y : ℝ) :
    (∫ t in x..y, r^2 - (t-c)^2) =
      (y-x)*r^2 - ((y-c)^3-(x-c)^3)/3 := by
  have hc : Continuous (fun t : ℝ => (t-c)^2) := by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_sub_right
      (fun t : ℝ => t^2),integral_pow]
  norm_num

/-- Integrate the cross-sectional areas to compute the normalized lens volume at separation
two. -/
theorem zone_int {u v : ℝ} (h1 : 2 ≤ u+v) (h2 : u-v ≤ 2) (h3 : v ≤ u) :
    (3/(4*Real.pi)) * (∫ t in 2-u..v, zone u v t * Real.pi) =
      (u+v-2)^2 * (4+4*(u+v)-3*(u-v)^2)/32 := by
  let T := (4+v^2-u^2)/4
  have h4 : 2-u ≤ T := by unfold T; nlinarith
  have h5 : T ≤ v := by unfold T; nlinarith
  have hc : Continuous (zone u v) := by unfold zone; fun_prop
  have hl : (∫ t in 2-u..T, zone u v t) = ∫ t in 2-u..T, u^2-(t-2)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h4] at ht
    exact min_eq_left (by unfold T at ht; linarith only [ht.2])
  have hr : (∫ t in T..v, zone u v t) = ∫ t in T..v, v^2-(t-0)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h5] at ht
    simp only [sub_zero]
    exact min_eq_right (by unfold T at ht; linarith only [ht.1])
  rw [intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ T)
      (hc.intervalIntegrable T _),hl,hr,arc_int,arc_int]
  unfold T
  field_simp
  ring

end YongLi
