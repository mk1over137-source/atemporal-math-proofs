module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiPolyBase
public import LiFlagVolumeBase
public import LiGram

@[expose] public section

/-!
Encode a chain of three increasingly constrained faces by three points and an ordered triple of
defining planes.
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

/-- Common region of a family of closed half-spaces. -/
def poly (u : ι → R3) (b : ι → ℝ) : Set R3 :=
  {x | ∀ i, ⟪x,u i⟫ ≤ b i}

/-- The first two points satisfy closest-point inequalities on successive faces. The last lies
on all three planes, with each new constraint strict at the preceding point. -/
structure Flag (u : ι → R3) (b : ι → ℝ) (p q r : R3) (i j k : ι) : Prop where
  mp : p ∈ poly u b
  mq : q ∈ poly u b
  mr : r ∈ poly u b
  si : 0 < b i
  sj : ⟪p,u j⟫ < b j
  sk : ⟪q,u k⟫ < b k
  pi : ⟪p,u i⟫ = b i
  qi : ⟪q,u i⟫ = b i
  ri : ⟪r,u i⟫ = b i
  qj : ⟪q,u j⟫ = b j
  rj : ⟪r,u j⟫ = b j
  rk : ⟪r,u k⟫ = b k
  pmin : ∀ y ∈ poly u b, ⟪y,u i⟫ = b i → ‖p‖^2 ≤ ⟪p,y⟫
  qmin : ∀ y ∈ poly u b, ⟪y,u i⟫ = b i → ⟪y,u j⟫ = b j → ‖q‖^2 ≤ ⟪q,y⟫

end YongLi
