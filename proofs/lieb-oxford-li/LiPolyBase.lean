module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiPacking

@[expose] public section

/-!
Specify the geometric volume estimate used for the weighted packing argument. One, two and
three simultaneous equalities impose successively larger squared-distance thresholds.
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

/-- A compact intersection of finitely many half-spaces containing the unit ball and
satisfying the three distance thresholds has normalized volume at least 1/0.78. -/
def PolyVolume : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : ι → R3) (b : ι → ℝ),
    let P := {x : R3 | ∀ i, inner ℝ x (u i) ≤ b i}
    IsCompact P → closedBall (0:R3) 1 ⊆ P →
    (∀ x ∈ P, ∀ i, inner ℝ x (u i) = b i → 1 ≤ ‖x‖^2) →
    (∀ x ∈ P, ∀ i j, i ≠ j → inner ℝ x (u i) = b i →
      inner ℝ x (u j) = b j → 4/3 ≤ ‖x‖^2) →
    (∀ x ∈ P, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      inner ℝ x (u i) = b i → inner ℝ x (u j) = b j →
      inner ℝ x (u k) = b k → 3/2 ≤ ‖x‖^2) →
    1/0.78 ≤ raw.space.real P
end YongLi
