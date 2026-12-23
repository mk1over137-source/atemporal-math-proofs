module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiSimplexChart
public import LiReduction

@[expose] public section

/-!
Model a flag simplex as the image of a compact set of coefficients. The chart omits only the
origin of this coefficient set.
-/

open MeasureTheory Set Metric Filter LiSimplex
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space

/-- Convex hull of the origin and the three flag points, allowing degenerate triples. -/
def flagSimplex (p q r : R3) : Set R3 :=
  {v | ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ 1 ∧ v = x • p + y • q + z • r}

/-- Map the three non-origin barycentric coefficients to their spatial point. -/
def flagMap (p q r : R3) (v : Coord) := v 0 • p + v 1 • q + v 2 • r

/-- Closed standard simplex of coefficient triples, including the origin. -/
def stdFlag : Set Coord :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ v 0+v 1+v 2 ≤ 1}

/-- The closed simplex is a compact subset of the unit cube. -/
theorem stdFlag_compact : IsCompact stdFlag := by
  have hc : IsClosed stdFlag := by
    unfold stdFlag
    simp only [ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))
  refine (isCompact_Icc (a:=(0:Coord)) (b:=(1:Coord))).of_isClosed_subset hc ?_
  rintro v ⟨h1,h2,h3,h4⟩
  constructor
  · intro i
    change 0 ≤ v i
    fin_cases i <;> simp <;> linarith
  · intro i
    change v i ≤ 1
    fin_cases i <;> simp <;> linarith

/-- The barycentric map takes the standard simplex onto the flag simplex. -/
theorem flagSimplex_image (p q r : R3) : flagSimplex p q r = flagMap p q r '' stdFlag := by
  ext v
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hs,rfl⟩
    exact ⟨![x,y,z],⟨hx,hy,hz,hs⟩,rfl⟩
  · rintro ⟨w,⟨hx,hy,hz,hs⟩,rfl⟩
    exact ⟨w 0,w 1,w 2,hx,hy,hz,hs,rfl⟩

/-- Each flag simplex is compact, even when the flag points are linearly dependent. -/
theorem flagSimplex_compact (p q r : R3) : IsCompact (flagSimplex p q r) := by
  rw [flagSimplex_image]
  exact stdFlag_compact.image (by unfold flagMap; fun_prop)

/-- Compactness gives measurability for the spatial volume calculation. -/
theorem flagSimplex_measurable (p q r : R3) : MeasurableSet (flagSimplex p q r) :=
  (flagSimplex_compact p q r).measurableSet

/-- The flag simplex is bounded and thus has finite volume. -/
theorem flagSimplex_bounded (p q r : R3) : Bornology.IsBounded (flagSimplex p q r) :=
  (flagSimplex_compact p q r).isBounded

/-- The positive-radius chart misses exactly the origin of the standard simplex. -/
theorem stdFlag_split : stdFlag = insert (0 : Coord) simplex := by
  ext v
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    rcases (show 0 ≤ v 0 + v 1 + v 2 by linarith).eq_or_lt with he|he
    · left
      ext i
      fin_cases i <;> simp <;> linarith
    · exact Or.inr ⟨h1,h2,h3,he,h4⟩
  rintro (rfl | ⟨h1,h2,h3,_,h4⟩)
  · simp [stdFlag]
  · exact ⟨h1,h2,h3,h4⟩

end YongLi
