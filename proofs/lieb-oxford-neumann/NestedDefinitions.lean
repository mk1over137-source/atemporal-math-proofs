-- Mohan Kolli · https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex. See NOTICE for upstream software.
module

public import Mathlib

/-!
# Definitions for the nested-ball inequalities

These are the definitions from the independent Challenge, in the same order.
Keeping them together makes auxiliary declarations for numerals reproducible.
-/

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "basis3" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Dirichlet integral over the ball of radius B, multiplied by 3/(4π). -/
def dirichlet (B : ℝ) (f : V → ℝ) := 3/(4*Real.pi) *
  ∫ x in ball (0 : V) B, ‖fderiv ℝ f x‖ ^ 2

/-- Regular boundary correction evaluated at the squared ratio of radii. -/
noncomputable def correctionCost (B θ : ℝ) : ℝ :=
  (2 / B) * (θ / (1-θ) + θ / (1+θ) + Real.log (1+θ) - Real.log (1-θ))

/-- Boundary correction less the inverse inner radius. -/
noncomputable def offset (B b : ℝ) : ℝ := correctionCost B (b^2/B^2) - 1/b

/-- Validity of an affine two-point estimate over the stated range of gaps. -/
def AffineAdmissible (b B A K : ℝ) : Prop :=
  ∀ (f : V → ℝ) (L : ℝ) (v w : V), ‖v‖ ≤ b → ‖w‖ ≤ b → 0 < L →
    (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y) →
    0 < f v - f w → f v - f w < 4*L*(B-b) →
    (f v - f w)^3 ≤ (A*L + K*(f v - f w)) * dirichlet B f

/-- All ratios at a prescribed difference d on an ordered pair. -/
def gapRatios (b B d : ℝ) : Set ℝ :=
  {r | ∃ (f : V → ℝ) (v w : V), ‖v‖ ≤ b ∧ ‖w‖ ≤ b ∧
    (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ dist x y) ∧
    f v - f w = d ∧ r = d^3 / dirichlet B f}

/-- Supremum of the attainable ratios. -/
def gapEnvelope (b B d : ℝ) := sSup (gapRatios b B d)

/-- Taylor polynomial through degree three. -/
def cubicModel (Q d : ℝ) :=
  8 + 3/4 * Q*d - 3/128 * Q^2*d^2 + 11/4096 * Q^3*d^3

/-- Magnitude of the regular field at an antipodal pole. -/
def poleSlope (B b : ℝ) : ℝ :=
  1/(4*b^2) + 4*b/(B^3*(1-(b^2/B^2)^2)^2)

/-- Scale minimizing the comparison bound. -/
noncomputable def optScale (L Q D : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + Q*D/(4*L)))

/-- Energies of global unit Lipschitz representatives anchored at zero. -/
def energySet (b B s : ℝ) : Set ℝ :=
  {e | ∃ (f : V → ℝ) (u v : V), LipschitzWith 1 f ∧ f 0 = 0 ∧
    ‖u‖ ≤ b ∧ ‖v‖ ≤ b ∧ f u - f v = s ∧ e = dirichlet B f}

/-- Least energy for the gap s. -/
def gapMinimum (b B s : ℝ) := sInf (energySet b B s)

/-- Forward difference step at resolution n. -/
def step (n : ℕ) : ℝ := (2:ℝ)⁻¹ ^ n

/-- Squared norm of the three forward differences divided by the squared step. -/
def pointCost (n : ℕ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ i : Fin 3, ((f (x + step n • basis3 i) - f x) / step n)^2

/-- Finite net with nonnegative quadrature weights and a uniform Lipschitz error estimate. -/
structure BallRule (R δ : ℝ) where
  /-- Finite set of quadrature points. -/
  pts : Finset V
  /-- Weight assigned to each quadrature point. -/
  weight : V → ℝ
  pts_subset : (pts : Set V) ⊆ closedBall 0 R
  cover : ∀ x ∈ closedBall (0:V) R, ∃ y ∈ pts, dist x y ≤ δ
  weight_nonneg : ∀ y, 0 ≤ weight y
  accuracy : ∀ (g : V → ℝ) {K : ℝ}, 0 ≤ K →
    (∀ x ∈ closedBall (0:V) R, ∀ y ∈ closedBall (0:V) R, |g x - g y| ≤ K * dist x y) →
    |(∑ y ∈ pts, weight y * g y) - 3 / (4 * Real.pi) * (∫ x in ball (0:V) R, g x)| ≤
      (max R 0)^3 * K * δ

/-- One rule for the pole search and one for the energy quadrature. -/
structure FiniteData (b B : ℝ) (n : ℕ) where
  /-- Net and quadrature rule on the inner ball for choosing the poles. -/
  poles : BallRule b ((step n)^2)
  /-- Quadrature on the smaller ball where forward differences stay inside. -/
  mesh : BallRule (B-step n) ((step n)^2)

section
variable {b B : ℝ} {n : ℕ}

/-- Vertices used by all constraints and one-step differences. -/
def FiniteData.nodes (D : FiniteData b B n) : Finset V :=
  insert 0 (D.poles.pts ∪ D.mesh.pts ∪
    D.mesh.pts.biUnion (fun x => Finset.univ.image (fun i : Fin 3 => x + step n • basis3 i)))

/-- Extend a node assignment by zero outside its finite domain. -/
def FiniteData.read (D : FiniteData b B n) (a : ↥D.nodes → ℝ) (x : V) : ℝ :=
  if hx : x ∈ D.nodes then a ⟨x,hx⟩ else 0

/-- Quadrature of the squared forward differences. -/
def FiniteData.evalCost (D : FiniteData b B n) (f : V → ℝ) : ℝ :=
  ∑ x ∈ D.mesh.pts, D.mesh.weight x * pointCost n f x

/-- Attainable costs over the list of relaxed pole constraints. -/
def programCosts (D : FiniteData b B n) (s : ℝ) : Set ℝ :=
  {c | ∃ a : ↥D.nodes → ℝ, LipschitzOnWith 1 (D.read a) (D.nodes : Set V) ∧
    D.read a 0 = 0 ∧ (∃ u ∈ D.poles.pts, ∃ v ∈ D.poles.pts,
      |D.read a u - D.read a v - s| ≤ 2 * (step n)^2) ∧ D.evalCost (D.read a) = c}
end

section
variable {B b : ℝ}

/-- Infimum of costs at one level of discretization. -/
def finiteMinimum {n : ℕ} (D : FiniteData b B n) (s : ℝ) := sInf (programCosts D s)
end

/-- Cost estimate parameter for restoring the exact gap. -/
def gapError (b h : ℝ) := 2*h^2 + 6*h + 2*Real.sqrt (2*b)*h

section
variable {B b : ℝ} {n : ℕ}

/-- Nodes for a single program with prescribed poles. -/
def pinnedNodes (D : FiniteData b B n) (v w : V) : Finset V :=
  insert v (insert w (insert 0 (D.mesh.pts ∪
    D.mesh.pts.biUnion (fun x => Finset.univ.image (fun i : Fin 3 => x + step n • basis3 i)))))

/-- Extend values on the prescribed-pole nodes by zero. -/
def pinnedRead (D : FiniteData b B n) (v w : V)
    (a : ↥(pinnedNodes D v w) → ℝ) (x : V) : ℝ :=
  if hx : x ∈ pinnedNodes D v w then a ⟨x,hx⟩ else 0

/-- Attainable costs with the difference imposed exactly at the poles. -/
def pinnedCosts (D : FiniteData b B n) (v w : V) (s : ℝ) : Set ℝ :=
  {c | ∃ a : ↥(pinnedNodes D v w) → ℝ,
    LipschitzOnWith 1 (pinnedRead D v w a) ↑(pinnedNodes D v w) ∧
    pinnedRead D v w a 0 = 0 ∧ pinnedRead D v w a v - pinnedRead D v w a w = s ∧
    D.evalCost (pinnedRead D v w a) = c}

end

end Neumann
