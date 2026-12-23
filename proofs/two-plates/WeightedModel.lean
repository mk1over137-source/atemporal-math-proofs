-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedEnergy
public import WeightedBlend

@[expose] public section

/-! # Quadratic radial weights and the two penalty terms -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

/-- Radial weight, extended by zero outside the open ball. -/
structure Domain (n : ℕ) where
  /-- Outer radius. -/
  B : ℝ
  /-- Density including the indicator. -/
  w : Space n → ℝ
  pos : ∀ x, ‖x‖ < B → 0 < w x
  off : ∀ x, B ≤ ‖x‖ → w x = 0
  anti : ∀ x y, ‖x‖ ≤ ‖y‖ → w y ≤ w x
  cont : ∀ x, ‖x‖ < B → ContinuousAt w x
  int : Integrable w

theorem Domain.nn (D : Domain n) (x : Space n) : 0 ≤ D.w x := by
  rcases lt_or_ge ‖x‖ D.B with hx|hx
  · exact (D.pos x hx).le
  · exact (D.off x hx).ge

/-- Profiles on the line. Values at negative radii are irrelevant. -/
structure Profiles where
  /-- Common upper bound. -/
  s : ℝ
  /-- Lipschitz bound of the two profiles. -/
  K : ℝ≥0
  /-- Lower profile. -/
  L : ℝ → ℝ
  /-- Upper profile. -/
  U : ℝ → ℝ
  hL : LipschitzWith K L
  hU : LipschitzWith K U
  down : Antitone L
  up : Monotone U
  bL : ∀ a, L a ∈ Icc 0 s
  bU : ∀ a, U a ∈ Icc 0 s

/-- A common range and Lipschitz bound for the selected functions. -/
def Profiles.Good (P : Profiles) (u : Space n → ℝ) : Prop :=
  LipschitzWith P.K u ∧ ∀ x, u x ∈ Icc 0 P.s

/-- Total unscaled squared violation, including when the profiles cross. -/
def penalty (P : Profiles) (w : Space n → ℝ) (p q : Space n) (u : Space n → ℝ) :=
  loss w P.L p u + loss w (fun a => -P.U a) q (fun x => -u x)

/-- Penalized energy in the local problem. -/
def cost (P : Profiles) (w : Space n → ℝ) (l : ℝ) (p q : Space n) (u : Space n → ℝ) :=
  energy w u + l * penalty P w p q u

/-- One step with a prescribed vector field. -/
def drift (D : Space n → Space n) (h : ℝ) (x : Space n) := x - h • D x

/-- A finite list of confinement terms. The index may include the exterior term. -/
structure Shells (ι : Type) where
  /-- Nonnegative coefficients. -/
  a : ι → ℝ
  /-- Radii of the projection balls. -/
  R : ι → ℝ
  ha : ∀ i, 0 ≤ a i
  hR : ∀ i, 0 < R i

variable {ι : Type} [Fintype ι]

/-- A single term in the confining potential. -/
def shell (B m : ℝ) (x : Space n) : ℝ := m / 2 * (max 0 (‖x‖ - B)) ^ 2

/-- The summed potential, including exterior confinement when present. -/
def Shells.V (S : Shells ι) (x : Space n) : ℝ := ∑ i, shell (S.R i) (S.a i) x

/-- The density on ambient space. -/
def Shells.weight (S : Shells ι) (x : Space n) : ℝ := Real.exp (-S.V x)

/-- Sum of the restoring forces at each sphere. -/
def Shells.force (S : Shells ι) (x : Space n) : Space n :=
  ∑ i, S.a i • (x - ballProj (S.R i) x)

/-- Sum of all coefficients. -/
def Shells.A (S : Shells ι) := ∑ i, S.a i

end Weighted
