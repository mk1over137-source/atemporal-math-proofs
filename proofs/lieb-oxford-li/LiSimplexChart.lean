module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import Mathlib.Tactic.FinCases
public import LiSimplexRadial

@[expose] public section

/-!
# Radial parametrization of the simplex

Removing the apex makes the inverse well defined on the whole integration domain.
-/

open Set
noncomputable section
namespace LiSimplex

/-- Triples of real coordinates for both the ray parameters and the simplex. -/
abbrev Coord := Fin 3 → ℝ

/-- Map a radius and two triangular coordinates to barycentric weights. -/
def chart (v : Coord) : Coord := ![v 0*(1-v 1), v 0*(v 1-v 2), v 0*v 2]

/-- Recover radius and triangular coordinates from weights with positive sum. -/
def unchart (w : Coord) : Coord :=
  ![w 0+w 1+w 2,(w 1+w 2)/(w 0+w 1+w 2),w 2/(w 0+w 1+w 2)]

/-- Radial and triangular parameter domain with the zero radius omitted. -/
def prism : Set Coord := {v | v 0 ∈ Ioc 0 1 ∧ v 1 ∈ Icc 0 1 ∧ v 2 ∈ Icc 0 (v 1)}

/-- Nonnegative barycentric weights with sum in `(0, 1]`. -/
def simplex : Set Coord := {w | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ w 0+w 1+w 2 ∈ Ioc 0 1}

/-- The map from radii and triangle parameters to the three non-origin
barycentric coordinates is bijective after dropping the apex. -/
theorem chart_bijective : BijOn chart prism simplex := by
  have hin : MapsTo chart prism simplex := by
    rintro v ⟨⟨hr,h1⟩,⟨_,ht⟩,⟨hu,hu'⟩⟩
    change 0 ≤ v 0 * (1-v 1) ∧ 0 ≤ v 0 * (v 1-v 2) ∧ 0 ≤ v 0 * v 2 ∧
      v 0*(1-v 1) + v 0*(v 1-v 2) + v 0*v 2 ∈ Ioc 0 1
    rw [show v 0*(1-v 1) + v 0*(v 1-v 2) + v 0*v 2 = v 0 by ring]
    exact ⟨mul_nonneg hr.le (sub_nonneg.mpr ht), mul_nonneg hr.le (sub_nonneg.mpr hu'),
      mul_nonneg hr.le hu, hr,h1⟩
  have hi : LeftInvOn unchart chart prism := by
    intro v hv
    have hr := hv.1.1
    have hs : v 0*(1-v 1) + v 0*(v 1-v 2) + v 0*v 2 = v 0 := by ring
    ext i
    fin_cases i <;> simp [chart,unchart,hs] <;> field_simp
    ring
  refine ⟨hin,hi.injOn,?_⟩
  rintro w ⟨hx,hy,hz,hs,hs'⟩
  refine ⟨unchart w,?_,?_⟩
  · exact ⟨⟨hs,hs'⟩, ⟨div_nonneg (add_nonneg hy hz) hs.le,
      (div_le_iff₀ hs).mpr (by linarith)⟩,
      div_nonneg hz hs.le, div_le_div_of_nonneg_right (by linarith) hs.le⟩
  · ext i
    fin_cases i <;> simp [chart,unchart] <;> field_simp <;> ring

/-- The weighted point in the simplex equals the scaled point on its face. -/
theorem chart_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Coord) (a b c : E) :
    chart v 0 • a + chart v 1 • b + chart v 2 • c = v 0 • face a b c (v 1) (v 2) := by
  simp [chart,face,smul_add,smul_smul]

end LiSimplex
