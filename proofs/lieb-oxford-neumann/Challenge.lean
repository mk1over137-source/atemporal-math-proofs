-- Mohan Kolli · https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex. See NOTICE for upstream software.
module

public import Mathlib

/-!
# Sharp Dirichlet energy bounds on nested balls

Statements from https://hexagonmath.org/2612.05614v1. The normalized energy integrates
the square of the derivative over the open outer ball. The Lipschitz constraint applies
on the closed ball. At gap s the envelope is the largest ratio of s³ to that energy.
The finite programs use two nets and forward differences. Prescribing the two poles
removes the search over their positions. The last theorem is the paper's application.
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

section
variable {b B L : ℝ} {v w : V} {f : V → ℝ}
/-- Local bound with explicit range and Lipschitz constant. -/
theorem two_point (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y)
    (hD : 0 < f v - f w) (hs : f v - f w < 4*L*(B-b)) :
    (f v - f w)^3 ≤ (8*L + 3/4 * offset B b * (f v - f w)) * dirichlet B f := by
  sorry
/-- Optimized coefficient and its strict improvement for nonzero offset. -/
theorem optimized (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y)
    (hD : 0 < f v - f w) (hs : f v - f w < 4*L*(B-b)) :
    let z := optScale L (offset B b) (f v - f w)
    (f v - f w)^3 ≤ 16*L/(z^2 * (3-z)) * dirichlet B f ∧
    (offset B b ≠ 0 → 16*L/(z^2 * (3-z)) < 8*L + 3/4 * offset B b * (f v - f w)) := by
  sorry
/-- Best constant term and then best linear coefficient. -/
theorem best_affine (hb : 0 < b) (hbB : b < B) :
    AffineAdmissible b B 8 (3/4 * offset B b) ∧
    ∀ A K, AffineAdmissible b B A K → 8 ≤ A ∧ (A = 8 → 3/4 * offset B b ≤ K) := by
  sorry
end

section
variable {B b : ℝ}
/-- Fourth-order term as the gap decreases to zero. -/
theorem small_gap_fourth_order (hb : 0 < b) (hbB : b < B) :
    Tendsto (fun s => (gapEnvelope b B s - cubicModel (offset B b) s) / s^4)
      (𝓝[>] 0) (𝓝 (-51/131072 * (offset B b)^4 - 3*(poleSlope B b)^2/128)) := by
  sorry
/-- Exact fourth-order loss of the optimized comparison. -/
theorem small_gap_optimized_loss (hb : 0 < b) (hbB : b < B) :
    Tendsto (fun s => (16 / ((optScale 1 (offset B b) s)^2 *
      (3-optScale 1 (offset B b) s)) - gapEnvelope b B s) / s^4)
      (𝓝[>] 0) (𝓝 (3*(poleSlope B b)^2/128)) := by
  sorry
/-- Admissible rules exist at every resolution. -/
theorem finiteData_exists (b B : ℝ) (n : ℕ) : Nonempty (FiniteData b B n) := by
  sorry
end

section
variable {B b s : ℝ}
/-- Positivity at all feasible positive gaps. -/
theorem gapMinimum_pos (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b) :
    0 < gapMinimum b B s := by
  sorry
/-- The ratio is attained at every positive feasible gap. -/
theorem gapRatio_greatest (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b) :
    IsGreatest (gapRatios b B s) (s^3 / gapMinimum b B s) := by
  sorry
/-- No admissible pair can have a gap exceeding the inner diameter. -/
theorem gap_above_diameter (hbB : b < B) (hs : 2*b < s) : gapRatios b B s = ∅ := by
  sorry
/-- Convergence for every sequence of admissible rules. -/
theorem finite_gap_optimum (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    (D : ∀ n, FiniteData b B n) :
    gapEnvelope b B s ∈ gapRatios b B s ∧
    gapEnvelope b B s = s^3 / gapMinimum b B s ∧
    Tendsto (fun n => s^3 / finiteMinimum (D n) s) atTop (𝓝 (gapEnvelope b B s)) := by
  sorry
/-- Two-sided discretization error at a specified resolution. -/
theorem finite_gap_bounds (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    {n : ℕ} (D : FiniteData b B n) (hsmall : 2*(step n)^2 < s) :
    finiteMinimum D s - 12*B^3*step n ≤ gapMinimum b B s ∧
    gapMinimum b B s ≤ finiteMinimum D s + 12*B^3*step n + 9*B^2*step n +
      36*B^2*gapError b (step n) := by
  sorry
end

section
variable {b B s : ℝ} {n : ℕ}
/-- Attainment in each finite list of programs. -/
theorem finiteMinimum_mem (D : FiniteData b B n) (hB : 0 < B) (hs : 0 < s)
    (hsb : s ≤ 2*b) : finiteMinimum D s ∈ programCosts D s := by
  sorry
end

section
variable {B b s : ℝ} {v w : V}
variable {f : V → ℝ}
variable {e : V}
/-- An antipodal competitor has no greater energy. -/
theorem heat_antipodal (hb : 0 < b) (hbB : b < B) (hs : 0 < s)
    (he : ‖e‖ = 1)
    (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : f v - f w = s) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g ≤ dirichlet B f := by
  sorry
/-- One program per resolution recovers the full envelope. -/
theorem heat_pinned_limit (hb : 0 < b) (hbB : b < B)
    (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1)
    (D : ∀ n, FiniteData b B n) :
    Tendsto (fun n => s^3 / sInf (pinnedCosts (D n) (b • e) ((-b) • e) s))
      atTop (𝓝 (gapEnvelope b B s)) := by
  sorry
/-- Two-sided error estimates for the single program. -/
theorem heat_pinned_bounds (hb : 0 < b) (hbB : b < B)
    (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1) {n : ℕ} (D : FiniteData b B n) :
    (pinnedCosts D (b • e) ((-b) • e) s).Nonempty ∧
    sInf (pinnedCosts D (b • e) ((-b) • e) s) - 12*B^3*step n ≤ gapMinimum b B s ∧
    gapMinimum b B s ≤ sInf (pinnedCosts D (b • e) ((-b) • e) s) +
      12*B^3*step n + 225*B^2*step n := by
  sorry
end

section
variable {b B s : ℝ} {e : V} {f : V → ℝ}
/-- All minimizing triples up to orthogonal motion and addition of a constant. -/
theorem minimizer_classification (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2 * b)
    (he : ‖e‖ = 1) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g = gapMinimum b B s ∧
      ∀ (f : V → ℝ) (v w : V), LipschitzOnWith 1 f (closedBall 0 B) →
        ‖v‖ ≤ b → ‖w‖ ≤ b → f v - f w = s →
        (dirichlet B f = gapMinimum b B s ↔
          ‖v‖ = b ∧ w = -v ∧ ∀ T : V ≃ₗᵢ[ℝ] V, T v = b • e →
            ∀ x ∈ closedBall (0 : V) B, f x = g (T x) + f w) := by
  sorry
/-- Symmetries fixing or exchanging the poles. -/
theorem pole_symmetries (hb : 0 < b) (hbB : b < B) (he : ‖e‖ = 1)
    (hs : 0 < s) (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (hp : f (b • e) = s) (hq : f ((-b) • e) = 0)
    (hm : dirichlet B f = gapMinimum b B s) (T : V ≃ₗᵢ[ℝ] V) :
    (T e = e → ∀ x ∈ closedBall (0 : V) B, f (T x) = f x) ∧
    (T e = -e → ∀ x ∈ closedBall (0 : V) B, f (T x) = s - f x) := by
  sorry
end

namespace Endpoint
/-- Application to probability laws with integrable nonnegative summed marginal. -/
theorem lieb_oxford {n : ℕ} (law : Measure (Fin n → V)) [IsProbabilityMeasure law]
    (ρ : V → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin n, law.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : V × V, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin n → V, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂law) +
      ENNReal.ofReal 1.450792758613765506 * ∫⁻ x : V, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) := by
  sorry

end Endpoint

end Neumann
