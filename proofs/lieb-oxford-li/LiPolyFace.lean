module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiPolyFlag

@[expose] public section

/-!
Select nearest points of compact faces and transfer their supporting inequalities to the lower
bound on a flag’s Gram form.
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

variable {ι : Type} {u : ι → R3} {b : ι → ℝ}

/-- Restriction of a set to a fixed affine hyperplane. -/
def sectionAt (S : Set R3) (d : R3) (c : ℝ) := S ∩ {x | ⟪x,d⟫ = c}

/-- A point of smallest norm in the given set when one exists, and zero otherwise. -/
def nearFace (S : Set R3) : R3 := by
  classical
  exact if h : ∃ p ∈ S, ∀ x ∈ S, ‖p‖ ≤ ‖x‖ then h.choose else 0

/-- An intersection of closed half-spaces is convex. -/
theorem poly_convex (u : ι → R3) (b : ι → ℝ) : Convex ℝ (poly u b) := by
  intro x hx y hy a c ha hc he i
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (hx i) ha,mul_le_mul_of_nonneg_left (hy i) hc,
    congrArg (fun z => z * b i) he]

/-- Intersecting with a plane preserves convexity. -/
theorem sectionAt_convex {S : Set R3} (hs : Convex ℝ S) (d : R3) (c : ℝ) :
    Convex ℝ (sectionAt S d c) := by
  refine hs.inter ?_
  intro x hx y hy a b _ _ he
  change ⟪x,d⟫ = c at hx
  change ⟪y,d⟫ = c at hy
  change ⟪a • x + b • y,d⟫ = c
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hx,hy,← add_mul,he,one_mul]

/-- Intersecting with a plane preserves compactness. -/
theorem sectionAt_compact {S : Set R3} (hs : IsCompact S) (d : R3) (c : ℝ) :
    IsCompact (sectionAt S d c) :=
  hs.inter_right (isClosed_eq (by fun_prop) continuous_const)

/-- On a nonempty compact convex set the selected point lies in the set and satisfies the
projection inequality. -/
theorem nearFace_spec {S : Set R3} (hc : IsCompact S) (hv : Convex ℝ S) {x : R3} (hx : x ∈ S) :
    nearFace S ∈ S ∧ ∀ y ∈ S, ‖nearFace S‖^2 ≤ ⟪nearFace S,y⟫ := by
  have he : ∃ p ∈ S, ∀ y ∈ S, ‖p‖ ≤ ‖y‖ := by
    obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn ⟨x,hx⟩ continuous_norm.continuousOn
    exact ⟨p,hp,isMinOn_iff.mp hm⟩
  rw [nearFace,dite_eq_left he]
  exact ⟨he.choose_spec.1, fun _ hy => closest_inner hv he.choose_spec.1 he.choose_spec.2 hy⟩

/-- If the origin belongs to the polytope then so does the entire simplex of each flag. -/
theorem flag_subset {p q r : R3} {i j k : ι} (f : Flag u b p q r i j k)
    (hz : (0:R3) ∈ poly u b) : flagSimplex p q r ⊆ poly u b := by
  rintro v ⟨a,c,d,ha,hc,hd,hs,rfl⟩ l
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
  have hl := hz l
  rw [inner_zero_left] at hl
  linarith only [mul_le_mul_of_nonneg_left (f.mp l) ha,
    mul_le_mul_of_nonneg_left (f.mq l) hc,mul_le_mul_of_nonneg_left (f.mr l) hd,
    mul_le_mul_of_nonneg_right hs hl]

/-- The three active-distance thresholds give the Gram bound needed for the simplex volume
estimate. -/
theorem flag_lower {p q r : R3} {i j k : ι} (f : Flag u b p q r i j k)
    (hp : 1 ≤ ‖p‖^2) (hq : 4/3 ≤ ‖q‖^2) (hr : 3/2 ≤ ‖r‖^2)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y+z)^2+(y+z)^2/3+z^2/6 ≤ ‖x • p + y • q + z • r‖^2 := by
  have hpq := hp.trans (f.pmin q f.mq f.qi)
  have hpr := hp.trans (f.pmin r f.mr f.ri)
  have hqr := hq.trans (f.qmin r f.mr f.ri f.rj)
  rw [flag_norm_expand p q r hx hy hz]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg x),
    mul_le_mul_of_nonneg_left hq (sq_nonneg y),mul_le_mul_of_nonneg_left hr (sq_nonneg z),
    mul_le_mul_of_nonneg_left hpq (mul_nonneg hx hy), mul_le_mul_of_nonneg_left hpr (mul_nonneg hx hz),
    mul_le_mul_of_nonneg_left hqr (mul_nonneg hy hz)]

end YongLi
