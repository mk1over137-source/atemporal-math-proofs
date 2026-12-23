module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiPolyBase
public import LiHalfspace
public import LiCentroid

@[expose] public section

/-!
Approximate the outer sphere by finitely many supporting planes. After contraction the strict
plane inequalities imply strict weighted distance comparisons.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space

/-- Truncation radius of a cell in units of its site radius. -/
def outerR := Real.sqrt (3/2)

/-- The squared truncation radius equals the vertex threshold. -/
theorem outerR_sq : outerR^2 = 3/2 := Real.sq_sqrt (by norm_num)

/-- The truncation ball contains the unit ball. -/
theorem outerR_one : 1 ≤ outerR := by
  unfold outerR
  exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Rescaling a nonzero site displacement by its inverse norm gives a unit vector. -/
theorem unit_normal {x : R3} (hx : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']

/-- A projection on any unit direction is at most the norm. -/
theorem inner_unit {y u : R3} (hu : ‖u‖ = 1) : ⟪y,u⟫ ≤ ‖y‖ := by
  have h := real_inner_le_norm y u
  rwa [hu,mul_one] at h

/-- Finitely many supporting planes of the truncating sphere suffice for a
prescribed dilation. This avoids any limiting sequence of approximating polytopes. -/
theorem finite_planes {l : ℝ} (hl : l < 1) :
    ∃ W : Finset (sphere (0:R3) 1), ∀ y : R3, (∀ v : ↥W, ⟪y,v.val.val⟫ ≤ outerR) →
      l * ‖y‖ ≤ outerR := by
  let V := sphere (0:R3) 1
  let U : ↥V → Set R3 := fun v => {y | l < ⟪y,v.val⟫}
  have ho : ∀ v, IsOpen (U v) := fun _ => isOpen_lt continuous_const (by fun_prop)
  have hu : V ⊆ ⋃ i, U i := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩
    have he : ‖y‖ = 1 := by simpa [V,mem_sphere] using hy
    change l < ⟪y,y⟫
    simpa only [real_inner_self_eq_norm_sq,he,one_pow] using hl
  obtain ⟨W,hw⟩ := (isCompact_sphere (0:R3) 1).elim_finite_subcover U ho hu
  refine ⟨W,?_⟩
  intro y hy
  rcases (norm_nonneg y).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact zero_le_one.trans outerR_one
  have he : ‖y‖⁻¹ • y ∈ V := by simp [V,unit_normal h]
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hw he)
  obtain ⟨hv',hpy⟩ := mem_iUnion.mp hv
  change l < ⟪‖y‖⁻¹ • y,v.val⟫ at hpy
  rw [real_inner_smul_left,← div_eq_inv_mul,lt_div_iff₀ h] at hpy
  exact hpy.le.trans (hy ⟨v,hv'⟩)

/-- Inside the truncation ball a strict plane inequality implies a strict weighted distance
inequality. -/
theorem weighted_strict {x y : R3} {a : ℝ} (ha : 0 < a)
    (hy : ‖y‖ ≤ outerR) (hp : 2 * ⟪y,x⟫ < ‖x‖^2 - offset ‖x‖ a) :
    ‖y‖ < ‖y-x‖ / a := by
  rw [lt_div_iff₀ ha]
  by_cases hshort : a ≤ 1 ∧ ‖y‖ < ‖x‖ / (1 + a)
  · have hb := (lt_div_iff₀ (by positivity : 0 < 1 + a)).mp hshort.2
    rw [norm_sub_rev]
    nlinarith only [hb, norm_sub_norm_le x y]
  suffices h : ‖y‖ ^ 2 * (a ^ 2 - 1) ≤ offset ‖x‖ a by
    apply (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) ha.le) (norm_nonneg _)).mp
    rw [norm_sub_sq_real]
    nlinarith only [h, hp]
  by_cases hs : a ≤ 1
  · rw [offset, ite_eq_left hs]
    apply mul_le_mul_of_nonpos_right _ (by nlinarith)
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
    exact le_of_not_gt (fun h => hshort ⟨hs,h⟩)
  rw [offset, ite_eq_right hs]
  have hb := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [outerR_sq] at hb
  exact mul_le_mul_of_nonneg_right hb (by nlinarith)

end YongLi
