module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiReduction

@[expose] public section

/-! Normalized supporting half-spaces for Li's weighted cells in §4. -/
open LiebOxford LiebOxford.Blueprint
open scoped InnerProductSpace

noncomputable section
namespace YongLi

/-- Correction to the squared-distance comparison for a neighboring site of relative radius a. -/
def offset (d a : ℝ) : ℝ :=
  if a ≤ 1 then (d / (1 + a)) ^ 2 * (a ^ 2 - 1) else 3 / 2 * (a ^ 2 - 1)

/-- Signed height of the comparison plane in the direction of the neighboring site. -/
def height (d a : ℝ) : ℝ := (d ^ 2 - offset d a) / (2 * d)

/-- When the neighboring radius is at most one the plane divides the distance in the ratio of
the radii. -/
theorem height_small {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (hs : a ≤ 1) :
    height d a = d / (1 + a) := by
  rw [height, offset, ite_eq_left hs]
  field_simp
  ring

/-- The prescribed separation places the comparison plane outside the open unit ball. -/
theorem height_ge_one {d a : ℝ} (ha : 0 < a) (hd : 2 ≤ d) (hsep : 2*a ≤ d) :
    1 ≤ height d a := by
  have hp : 0 < d := by linarith
  by_cases hs : a ≤ 1
  · rw [height_small hp ha hs, le_div_iff₀ (by positivity : 0 < 1 + a)]
    linarith
  rw [height, offset, ite_eq_right hs, le_div_iff₀ (by positivity : 0 < 2 * d)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hsep) (show 0 ≤ d + 2*a - 2 by linarith),
    mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ 5*a - 3 by linarith)]

/-- Express the comparison half-space equivalently with a unit normal or the displacement
vector. -/
theorem halfspace_iff {x y : R3} {a : ℝ} (hd : 0 < ‖x‖) :
    ⟪y, ‖x‖⁻¹ • x⟫_ℝ ≤ height ‖x‖ a ↔
      2 * ⟪y, x⟫_ℝ ≤ ‖x‖ ^ 2 - offset ‖x‖ a := by
  rw [real_inner_smul_right, height, le_div_iff₀ (by positivity : 0 < 2 * ‖x‖)]
  field_simp

/-- On the plane the offset is the difference of the squared distances to the two sites. -/
theorem plane_distance {x y : R3} {a : ℝ}
    (hp : 2 * ⟪y, x⟫_ℝ = ‖x‖ ^ 2 - offset ‖x‖ a) :
    ‖y - x‖ ^ 2 = ‖y‖ ^ 2 + offset ‖x‖ a := by
  rw [norm_sub_sq_real, hp]
  ring

/-- A sufficient linear constraint for the actual weighted cell comparison,
including the short radial range where direct substitution fails. -/
theorem weighted_of_halfspace {x y : R3} {a : ℝ} (ha : 0 < a)
    (hy : y ∈ Metric.closedBall (0 : R3) (Real.sqrt (3 / 2)))
    (hp : 2 * ⟪y, x⟫_ℝ ≤ ‖x‖ ^ 2 - offset ‖x‖ a) :
    ‖y‖ ≤ ‖y - x‖ / a := by
  rw [le_div_iff₀ ha]
  by_cases hshort : a ≤ 1 ∧ ‖y‖ ≤ ‖x‖ / (1 + a)
  · have hb := (le_div_iff₀ (by positivity : 0 < 1 + a)).mp hshort.2
    rw [norm_sub_rev]
    nlinarith only [hb, norm_sub_norm_le x y]
  suffices h : ‖y‖ ^ 2 * (a ^ 2 - 1) ≤ offset ‖x‖ a by
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) ha.le) (norm_nonneg _)).mp
    rw [norm_sub_sq_real]
    nlinarith only [h, hp]
  by_cases hs : a ≤ 1
  · rw [offset, ite_eq_left hs]
    apply mul_le_mul_of_nonpos_right _ (by nlinarith)
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
    exact (lt_of_not_ge (fun h => hshort ⟨hs, h⟩)).le
  rw [offset, ite_eq_right hs]
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hb := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hy
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3 / 2)] at hb
  exact mul_le_mul_of_nonneg_right hb (by nlinarith)

end YongLi
