module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Data.Sym.Sym2

/-!
# Pairwise FCC crystallization for localized radial interactions

For sufficiently narrow wells the excess energy infimum has surface order for every
positive population, and the periodic equality cases are exactly rigid images of FCC.
Theorems 1 and 2, Proposition 12.1 and auxiliary estimates use the definitions below.
The statements are independent of the proof modules. Only these eight statements
have holes here. The corresponding proof terms are in Solution.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Classical Topology RealInnerProductSpace

noncomputable section

namespace PairwiseFCC

/-- Real Euclidean three-space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Embed integer triples into the physical coordinate system. -/
def grid (z : Fin 3 → ℤ) : Point := WithLp.toLp 2 fun i => (z i : ℝ)

/-- The even coordinate-sum lattice scaled to nearest-neighbour distance one. -/
def lattice : Set Point :=
  {x | ∃ z : Fin 3 → ℤ, Even (∑ i, z i) ∧ x = (Real.sqrt 2)⁻¹ • grid z}

/-- Every two distinct atoms are strictly outside the repulsive core. -/
def separated (α : ℝ) (X : Finset Point) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 - α < dist x y

/-- Other atoms within the upper cutoff around x. -/
def contacts (α : ℝ) (X : Finset Point) (x : Point) : Finset Point :=
  X.filter fun y => y ≠ x ∧ dist x y ≤ 1 + α

/-- Atoms having fewer than twelve contacts. -/
def deficient (α : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => (contacts α X x).card < 12

/-- Atoms at distance strictly greater than L from every deficient atom. -/
def good (α L : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => ∀ y ∈ deficient α X, L < dist x y

/-- Indicator of twelve contacts and six ordered far pairs among them. -/
def hexType (α : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  let S := contacts α X x
  if S.card = 12 ∧ (S.offDiag.filter fun e => 1.96 < dist e.1 e.2).card = 6 then 1 else 0

/-- Total signed deficit relative to twelve contacts per atom. -/
def missing (α : ℝ) (X : Finset Point) : ℝ :=
  ∑ x ∈ X, (12 - ((contacts α X x).card : ℝ))

/-- Sum of squared length errors on unordered contacts. -/
def strain (α : ℝ) (X : Finset Point) : ℝ :=
  (∑ x ∈ X, ∑ y ∈ contacts α X x, (dist x y - 1) ^ 2) / 2

/-- Number of good sites of hexagonal type, as a real number. -/
def hexCount (α L : ℝ) (X : Finset Point) : ℝ :=
  ∑ x ∈ good α L X, hexType α X x

/-- Finite pair energy, counting each unordered pair once. -/
def energy (V : ℝ → ℝ) (X : Finset Point) : ℝ :=
  (∑ e ∈ X.offDiag, V (dist e.1 e.2)) / 2

/-- Nonzero vectors of the scaled FCC lattice. -/
abbrev Vec := {x : Point // x ∈ lattice ∧ x ≠ 0}

/-- Half the lattice sum at the origin. Convergence is a separate assertion. -/
def bulk (V : ℝ → ℝ) : ℝ := (∑' v : Vec, V ‖v.val‖) / 2

/-- P01 assumptions, including vanishing lattice stress and a supporting quadratic. -/
def admissible (κ α : ℝ) (V : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 V (Set.Ici 0) ∧
  (∀ b : ℝ, 1 + α ≤ b → AbsolutelyContinuousOnInterval (deriv V) (1 + α) b) ∧
  V 1 = -1 ∧ Tendsto V atTop (𝓝 0) ∧
  (∀ r ∈ Set.Icc 0 (1 - α), α⁻¹ ≤ V r) ∧
  (∀ t : ℝ, |t| ≤ α → -1 + deriv V 1 * t + κ * t ^ 2 ≤ V (1 + t)) ∧
  (∀ᵐ r ∂volume.restrict (Set.Icc (1 + α) (Real.sqrt (7 / 2))),
    |deriv (deriv V) r| ≤ α ^ ((1 : ℝ) / 4)) ∧
  (∀ᵐ r ∂volume.restrict (Set.Ici (Real.sqrt (7 / 2))),
    |deriv (deriv V) r| ≤ α * (r ^ 10)⁻¹) ∧
  Real.sqrt α ≤ V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3) ∧
  HasSum (fun v : Vec => ‖v.val‖ * deriv V ‖v.val‖) 0

/-- P06 target for smooth potentials with an exact attractive tail from radius three. -/
def nonemptyClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∃ V : ℝ → ℝ, admissible κ α V ∧ (∀ n : ℕ, ContDiff ℝ n V) ∧
      ∀ r : ℝ, 3 ≤ r → V r = -d * α * (r ^ 8)⁻¹

/-- Energy above the FCC reference for all sets of N distinct points. -/
def excesses (V : ℝ → ℝ) (N : ℕ) : Set ℝ :=
  {t | ∃ X : Finset Point, X.card = N ∧ t = energy V X - N * bulk V}

/-- P02 two-sided surface bound on the infimum, including nonemptiness and boundedness. -/
def finiteClaim (V : ℝ → ℝ) (c C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → (excesses V N).Nonempty ∧ BddBelow (excesses V N) ∧
    c * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ sInf (excesses V N) ∧
    sInf (excesses V N) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)

/-- P40 convergence along all sufficiently large closed ball cuts of the lattice. -/
def ballClaim (V : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
    ∃ X : Finset Point, ↑X = lattice ∩ Metric.closedBall (0 : Point) R ∧
      X.Nonempty ∧ |energy V X / X.card - bulk V| < ε

/-- An arbitrary invertible real linear change of coordinates. -/
abbrev BasisMap := Point ≃ₗ[ℝ] Point

/-- A nonempty motif of distinct representatives modulo the given period lattice. -/
def validBasis (A : BasisMap) (B : Finset Point) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin 3 → ℤ, x - y = A (grid z) → x = y

/-- All integer translates of a motif in basis coordinates. -/
def crystal (A : BasisMap) (B : Finset Point) : Set Point :=
  {y | ∃ x ∈ B, ∃ z : Fin 3 → ℤ, y = x + A (grid z)}

/-- Interaction of one atom with a periodic site, excluding self-interaction. -/
def outgoing (V : ℝ → ℝ) (P : Set Point) (x : Point) (y : P) : ℝ :=
  if y.val = x then 0 else V (dist x y.val)

/-- Energy per site averaged over a motif, correcting for double counting. -/
def periodEnergy (V : ℝ → ℝ) (A : BasisMap) (B : Finset Point) : ℝ :=
  (∑ x ∈ B, ∑' y, outgoing V (crystal A B) x y) / (2 * (B.card : ℝ))

/-- P41–P42 summability and equality up to orthogonal motion and translation. -/
def periodicClaim (V : ℝ → ℝ) : Prop :=
  ∀ (A : BasisMap) (B : Finset Point), validBasis A B →
    (∀ x ∈ B, Summable (outgoing V (crystal A B) x)) ∧
    bulk V ≤ periodEnergy V A B ∧
    (periodEnergy V A B = bulk V ↔
      ∃ (R : Point ≃ₗᵢ[ℝ] Point) (p : Point), crystal A B = (fun x => p + R x) '' lattice)

/-- P37 control of missing contacts, good hexagonal sites and strain on separated sets. -/
def coercive (V : ℝ → ℝ) (α L c : ℝ) : Prop :=
  ∀ X : Finset Point, X.Nonempty → separated α X →
    c * (missing α X + Real.sqrt α * hexCount α L X + strain α X) ≤
      energy V X - X.card * bulk V

/-- P02 target with constants uniform over admissible interactions and sizes. -/
def mainClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      Summable (fun v : Vec => V ‖v.val‖) ∧
        finiteClaim V c C ∧ ballClaim V ∧ periodicClaim V

/-- P37 target with geometric collar chosen before the well constant. -/
def coerciveClaim : Prop :=
  ∃ L : ℝ, 16 < L ∧ ∀ κ : ℝ, 0 < κ → ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      coercive V α L c

/-- Unoriented pairs of points, allowing repetition until unit length is imposed. -/
abbrev Edge := Sym2 Point

/-- Unoriented unit edge with both endpoints on the lattice. -/
def unitBond (e : Edge) : Prop :=
  ∃ i ∈ lattice, ∃ j ∈ lattice, ‖j - i‖ = 1 ∧ e = s(i, j)

/-- First variation of unit length, written symmetrically in the endpoints. -/
def edgeForm (w : Point → Point) : Edge → ℝ :=
  Sym2.lift ⟨fun i j => inner ℝ (j - i) (w j - w i), by
    intro i j
    dsimp only
    rw [← neg_sub i j, ← neg_sub (w i) (w j), inner_neg_left, inner_neg_right, neg_neg]⟩

/-- First variation of the distance from the origin to v for nonzero v. -/
def longForm (v : Point) (w : Point → Point) : ℝ :=
  inner ℝ v (w v - w 0) / ‖v‖

/-- One array expresses the long variation for every velocity field. -/
def represents (v : Point) (E : Finset Edge) (c : Edge → ℝ) : Prop :=
  ∀ w : Point → Point, longForm v w = ∑ e ∈ E, c e * edgeForm w e

/-- Both endpoints are within the cell diameter of the reference segment. -/
def nearSegment (v : Point) (e : Edge) : Prop :=
  ∀ x ∈ e, ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (t • v) ≤ Real.sqrt 2

/-- Uniform support, mass, dilation and covariance requirements of P26. -/
def family (C : ℝ) (E : Point → Finset Edge) (c : Point → Edge → ℝ) : Prop :=
  ∀ v ∈ lattice, 1 < ‖v‖ →
    (∀ e ∈ E v, unitBond e ∧ nearSegment v e ∧ ‖c v e‖ ≤ C) ∧
    (∀ e ∉ E v, c v e = 0) ∧
    represents v (E v) (c v) ∧
    (∑ e ∈ E v, |c v e|) ≤ C * ‖v‖ ∧
    (∑ e ∈ E v, c v e) = ‖v‖ ∧
    ∀ R : Point ≃ₗᵢ[ℝ] Point, R '' lattice = lattice →
      ∀ e : Edge, c (R v) (Sym2.map R e) = c v e

/-- P26 existence of an equivariant reconstruction at every lattice scale. -/
def reconstructionClaim : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ E c, family C E c

/-- Sharp lower bound on coefficient mass for any unit-edge representation. -/
def dilationClaim : Prop :=
  ∀ (v : Point) (E : Finset Edge) (c : Edge → ℝ),
    (∀ e ∈ E, unitBond e) → represents v E c →
      (∑ e ∈ E, c e) = ‖v‖ ∧ ‖v‖ ≤ ∑ e ∈ E, |c e|

/-- Integer coordinates in the mesh, in physical length units. -/
def meshPoint (z : Fin 3 → ℤ) : Point := (Real.sqrt 2)⁻¹ • grid z

/-- The nth lattice site in the positive first coordinate direction. -/
def axialSite (n : ℕ) : Point := meshPoint ![2 * (n : ℤ), 0, 0]

/-- The mass and the joint mass and peak inequalities hold without restricting support. -/
def axialLower : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (E : Finset Edge) (c : Edge → ℝ) (B : ℝ),
    0 ≤ B → (∀ e ∈ E, unitBond e ∧ |c e| ≤ B) → represents (axialSite n) E c →
    3 * ‖axialSite n‖ ≤ ∑ e ∈ E, |c e| ∧
    3 * ‖axialSite n‖ + 2 * Real.sqrt 2 ≤ (∑ e ∈ E, |c e|) + 8 * B

/-- Attainment within the tube of radius one over the square root of two. -/
def axialUpper : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (E : Finset Edge) (c : Edge → ℝ),
    (∀ e ∈ E, unitBond e ∧ |c e| ≤ Real.sqrt 2 / 4 ∧
      ∀ x ∈ e, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        dist x (t • axialSite n) ≤ (Real.sqrt 2)⁻¹) ∧
    represents (axialSite n) E c ∧ (∑ e ∈ E, |c e|) = 3 * ‖axialSite n‖

/-- P38 asks for at least (1 − α)² N^(2/3)/4 deficient sites, with their count bounded by the
total missing contacts. -/
def surfaceClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ X : Finset Point, X.Nonempty → separated α X →
      (1 - α) ^ 2 * (X.card : ℝ) ^ ((2 : ℝ) / 3) / 4 ≤ ((deficient α X).card : ℝ) ∧
      ((deficient α X).card : ℝ) ≤ missing α X

/-- Theorem 1. Uniform surface order, convergence on FCC balls and periodic equality. -/
theorem crystallization : mainClaim := by sorry

/-- P37. Separated clusters pay for missing contacts, hexagonal environments and strain. -/
theorem coercivity : coerciveClaim := by sorry

/-- P06. Smooth examples have an exact attractive inverse-eighth-power tail for radii at least three. -/
theorem smoothExample : nonemptyClaim := by sorry

/-- Section 2.2. Every admissible width below one tenth is less than 56 divided by a billion. -/
theorem widthBound {κ α : ℝ} {V : ℝ → ℝ}
    (hα : 0 < α) (ha : α < 1 / 10) (hv : admissible κ α V) :
    α < 56 / 1000000000 := by sorry

/-- Theorem 2. One equivariant family with tube support, bounded coefficients and linear mass. -/
theorem reconstruction : reconstructionClaim := by sorry

/-- Theorem 2. Dilation gives a signed sum and a lower bound for every representation. -/
theorem massBound : dilationClaim := by sorry

/-- Proposition 12.1. Exact axial mass and least peak at that mass, both attained. -/
theorem axialCosts : axialLower ∧ axialUpper := by sorry

/-- P38. Lower bound for the number of deficient sites, including the factor (1 − α)². -/
theorem deficientSites : surfaceClaim := by sorry

end PairwiseFCC
