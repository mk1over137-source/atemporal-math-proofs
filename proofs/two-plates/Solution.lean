-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedCheck
public import WeightedAntipodal
public import WeightedCapacity
public import WeightedPoint
public import WeightedDistribution
public import WeightedInterval

/-!
# Antipodal placement minimizes the Dirichlet energy of two plates in a ball

Theorems from Mohan Kolli, https://hexagonmath.org/2612.05601v1.
Fix the heights of the two plates at s and zero. The centers can move within a
concentric ball of radius b. At the minimizing placements they form a diameter.
The values on the outer boundary are free except where a plate meets it.

The sums below run over finite sets of shells. Take k = 0 for the unweighted problem.
The order on profiles in the obstacle theorem is the order on displacement from
the respective center. The graph of the gradient is closed in the product of the
two L² spaces. The capacity problem uses this graph without any Lipschitz bound.
-/

@[expose] public section

noncomputable section
namespace TwoPlates

open Metric MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace

/-- Euclidean space with the real inner product. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The class of radial weights in equation (1), extended by zero off the open ball. -/
def weight {n k : ℕ} (a R : Fin k → ℝ) (B : ℝ) : Space n → ℝ :=
  (ball (0 : Space n) B).indicator fun x =>
    Real.exp (-(∑ i, a i / 2 * (max 0 (‖x‖ - R i)) ^ 2))

/-- A plate may be truncated by the outer ball or reduced to one point. -/
def admissible {n : ℕ} (B α β s : ℝ) (p q : Space n) (u : Space n → ℝ) : Prop :=
  LipschitzOnWith 1 u (closedBall 0 B) ∧
    (∀ x ∈ closedBall (0 : Space n) B, ‖x - p‖ ≤ α → u x = s) ∧
    (∀ x ∈ closedBall (0 : Space n) B, ‖x - q‖ ≤ β → u x = 0)

/-- Weighted energy. Values of u outside the closed ball do not affect it. -/
def energy {n : ℕ} (w u : Space n → ℝ) : ℝ := ∫ x, w x * ‖fderiv ℝ u x‖ ^ 2

/-- Minimum energy in the extended nonnegative reals, with infeasibility worth infinity. -/
def cost {n k : ℕ} (a R : Fin k → ℝ) (B α β s : ℝ) (p q : Space n) : ℝ≥0∞ :=
  ⨅ (u : Space n → ℝ) (_ : admissible B α β s p q u), ENNReal.ofReal (energy (weight a R B) u)

/-- Monotonicity on each sphere about a point on the segment of the two axial centers. -/
def aligned {n : ℕ} (b : ℝ) (x y : Space n) (u : Space n → ℝ) : Prop :=
  ∀ (ρ τ : ℝ) (d : Space n), ‖d‖ = 1 → ρ ∈ Icc 0 b → τ ∈ Icc 0 b →
    x = ρ • d → y = (-τ) • d → ∀ c ∈ Icc (-τ) ρ, ∀ z z' : Space n,
      ‖z - c • d‖ = ‖z' - c • d‖ → ⟪z', d⟫_ℝ ≤ ⟪z, d⟫_ℝ → u z' ≤ u z

/-- The two comparisons, ordered attainment at finite values, and uniqueness modulo
constants for all centers in the inner ball. Use zero shells for the constant density. -/
theorem obstacle_explicit {n k : ℕ} (a R : Fin k → ℝ) (L U : ℝ → ℝ)
    (K : ℝ≥0) (s B b r t : ℝ) (p q e : Space n)
    (ha : ∀ i, 0 ≤ a i) (hR : ∀ i, 0 < R i) (hB : 0 < B)
    (hb : b ≤ B) (hbR : ∀ i, b ≤ R i)
    (hL : LipschitzWith K L) (hU : LipschitzWith K U) (hd : Antitone L) (hu : Monotone U)
    (bL : ∀ z, L z ∈ Icc 0 s) (bU : ∀ z, U z ∈ Icc 0 s)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b) :
    let Ω := ball (0 : Space n) B
    let w := Ω.indicator fun x => Real.exp (-(∑ i, a i / 2 * (max 0 (‖x‖ - R i)) ^ 2))
    let graph := fun (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) =>
      AEStronglyMeasurable u volume ∧
      MemLp u 2 (volume.restrict Ω) ∧ MemLp G 2 (volume.restrict Ω) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
        (∫ x in Ω, (v x - u x) ^ 2) ≤ ε ∧ (∫ x in Ω, ‖fderiv ℝ v x - G x‖ ^ 2) ≤ ε
    let feasible := fun (x y : Space n) (u : Space n → ℝ) =>
      ∀ᵐ z, ‖z‖ < B → L ‖z - x‖ ≤ u z ∧ u z ≤ U ‖z - y‖
    let E := fun G : Space n → Space n →L[ℝ] ℝ =>
      ENNReal.ofReal (∫ x, w x * ‖G x‖ ^ 2)
    let value := fun x y : Space n =>
      ⨅ (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ)
        (_ : graph u G) (_ : feasible x y u), E G
    let minimizes := fun x y u G => graph u G ∧ feasible x y u ∧ E G = value x y
    let aligned := fun (x y : Space n) (u : Space n → ℝ) =>
      ∀ (ρ τ : ℝ) (d : Space n), ‖d‖ = 1 → ρ ∈ Icc 0 b → τ ∈ Icc 0 b →
        x = ρ • d → y = (-τ) • d → ∀ c ∈ Icc (-τ) ρ, ∀ z z' : Space n,
          ‖z - c • d‖ = ‖z' - c • d‖ → ⟪z', d⟫_ℝ ≤ ⟪z, d⟫_ℝ → u z' ≤ u z
    value (r • e) ((-t) • e) ≤ value (‖p‖ • e) ((-‖q‖) • e) ∧
    value (‖p‖ • e) ((-‖q‖) • e) ≤ value p q ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b → value x y ≠ ⊤ →
      ∃ u, (LipschitzWith K u ∧ ∀ z, u z ∈ Icc 0 s) ∧ aligned x y u ∧
        minimizes x y u (fderiv ℝ u)) ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b → ∀ u v G H,
      minimizes x y u G → minimizes x y v H → ∃ c : ℝ, ∀ᵐ z, ‖z‖ < B → u z - v z = c) :=
  Weighted.obstacle_explicit a R L U K s B b r t p q e ha hR hB hb hbR hL hU hd hu bL bU
    he hp hq hr ht

/-- Corollary 6. Polarization and outward motion decrease the cost weakly. The separation
condition is exact. A finite infimum has a unique minimizer on the closed ball. -/
theorem plate_comparison {n k : ℕ} (a R : Fin k → ℝ) (B b r t α β s : ℝ) (p q e : Space n)
    (ha : ∀ i, 0 ≤ a i) (hR : ∀ i, 0 < R i) (hB : 0 < B) (hb : b ≤ B)
    (hbR : ∀ i, b ≤ R i) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b) :
    let P : Space n → Space n → ℝ≥0∞ := cost a R B α β s
    P (r • e) ((-t) • e) ≤ P (‖p‖ • e) ((-‖q‖) • e) ∧
    P (‖p‖ • e) ((-‖q‖) • e) ≤ P p q ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b →
      ((∃ u, admissible B α β s x y u) ↔ α + β + s ≤ ‖x - y‖)) ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b → P x y ≠ ⊤ →
      ∃ u, LipschitzWith 1 u ∧ (∀ z, u z ∈ Icc 0 s) ∧ aligned b x y u ∧
        admissible B α β s x y u ∧ ENNReal.ofReal (energy (weight a R B) u) = P x y ∧
        ∀ v, admissible B α β s x y v → ENNReal.ofReal (energy (weight a R B) v) = P x y →
          EqOn v u (closedBall 0 B)) :=
  Weighted.Shells.plates (ι := Fin k) ⟨a, R, ha, hR⟩ hB hb hbR hα hβ hs he hp hq hr ht

/-- Corollary 7. For point constraints a single function on the specified diameter
beats every trial at every pair of points, including the endpoint s = 2b. -/
theorem diameter_minimum {n k : ℕ} (a R : Fin k → ℝ) (B b s : ℝ) (e : Space n)
    (ha : ∀ i, 0 ≤ a i) (hR : ∀ i, 0 < R i) (hB : 0 < B) (hb : b ≤ B)
    (hbR : ∀ i, b ≤ R i) (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1) :
    ∃ g : Space n → ℝ, LipschitzWith 1 g ∧ (∀ z, g z ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧
      ∀ p q : Space n, ‖p‖ ≤ b → ‖q‖ ≤ b → ∀ f : Space n → ℝ,
        LipschitzOnWith 1 f (closedBall 0 B) → f p - f q = s →
          energy (weight a R B) g ≤ energy (weight a R B) f :=
  Weighted.Shells.diameter_minimum (ι := Fin k) ⟨a, R, ha, hR⟩ hB hb hbR hs hsb he

/-- Section 6. Free-boundary capacity with almost everywhere plate constraints decreases
weakly under both moves. Separation by a positive gap suffices for finiteness. -/
theorem capacity_comparison {n k : ℕ} (a R : Fin k → ℝ) (B b r t α β : ℝ) (p q e : Space n)
    (ha : ∀ i, 0 ≤ a i) (hR : ∀ i, 0 < R i) (hB : 0 < B) (hb : b ≤ B)
    (hbR : ∀ i, b ≤ R i) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t)
    (hr : r ≤ b) (ht : t ≤ b) :
    let Ω := ball (0 : Space n) B
    let graph := fun (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) =>
      AEStronglyMeasurable u volume ∧
      MemLp u 2 (volume.restrict Ω) ∧ MemLp G 2 (volume.restrict Ω) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
        (∫ x in Ω, (v x - u x) ^ 2) ≤ ε ∧ (∫ x in Ω, ‖fderiv ℝ v x - G x‖ ^ 2) ≤ ε
    let F := fun x y : Space n =>
      ⨅ (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) (_ : graph u G)
        (_ : ∀ᵐ z, ‖z‖ < B → ‖z - x‖ ≤ α → u z = 1)
        (_ : ∀ᵐ z, ‖z‖ < B → ‖z - y‖ ≤ β → u z = 0),
        ENNReal.ofReal (∫ z, weight a R B z * ‖G z‖ ^ 2)
    F (r • e) ((-t) • e) ≤ F (‖p‖ • e) ((-‖q‖) • e) ∧
    F (‖p‖ • e) ((-‖q‖) • e) ≤ F p q ∧ (α + β < ‖p - q‖ → F p q ≠ ⊤) :=
  Weighted.Shells.capacity_comparison (ι := Fin k) ⟨a, R, ha, hR⟩ hB hb hbR he hp hq hr ht α β

/-- Theorem 8. With feasible plates on opposite rays, increasing their separation by
moving either or both outward strictly reduces the cost. -/
theorem plates_strict {n k : ℕ} (a R : Fin k → ℝ) (B b r t r' t' α β s : ℝ) (e : Space n)
    (ha : ∀ i, 0 ≤ a i) (hR : ∀ i, 0 < R i) (hn : 1 ≤ n) (hb : b < B)
    (hbR : ∀ i, b ≤ R i) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (hr : 0 ≤ r) (ht : 0 ≤ t) (hm : r ≤ r') (hk : t ≤ t')
    (hr' : r' ≤ b) (ht' : t' ≤ b) (hg : α + β + s ≤ r + t) (hd : r + t < r' + t') :
    cost a R B α β s (r' • e) ((-t') • e) < cost a R B α β s (r • e) ((-t) • e) :=
  Weighted.Shells.plates_strict (ι := Fin k) ⟨a, R, ha, hR⟩ hn hb hbR hα hβ hs he hr ht hm hk
    hr' ht' hg hd

/-- Theorem 9. At equal radii of the centers, moving the second center to the
antipode strictly improves any feasible non-antipodal placement. -/
theorem plate_strict_angular {n k : ℕ} (a R : Fin k → ℝ) (B b α β s : ℝ) (p q : Space n)
    (ha : ∀ i, 0 ≤ a i) (hR : ∀ i, 0 < R i) (hb : b < B) (hbR : ∀ i, b ≤ R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (hp : ‖p‖ ≤ b) (heq : ‖p‖ = ‖q‖) (hf : cost a R B α β s p q ≠ ⊤) (hne : q ≠ -p) :
    cost a R B α β s p (-p) < cost a R B α β s p q :=
  Weighted.Shells.plate_strict_angular (ι := Fin k) ⟨a, R, ha, hR⟩ hb hbR hα hβ hs hp heq hf hne

/-- Theorem 9. Under the sharp feasibility condition, equality with the minimum
holds precisely for the ordered diameters. Either plate can be a point. -/
theorem plate_minimum_iff {n k : ℕ} (a R : Fin k → ℝ) (B b α β s : ℝ) (p q e : Space n)
    (ha : ∀ i, 0 ≤ a i) (hR : ∀ i, 0 < R i) (hn : 1 ≤ n) (hb : b < B)
    (hbR : ∀ i, b ≤ R i) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) (hg : α + β + s ≤ b + b) :
    cost a R B α β s p q = cost a R B α β s (b • e) ((-b) • e) ↔ ‖p‖ = b ∧ q = -p :=
  Weighted.Shells.plate_minimum_iff (ι := Fin k) ⟨a, R, ha, hR⟩ hn hb hbR hα hβ hs he hp hq hg

end TwoPlates
