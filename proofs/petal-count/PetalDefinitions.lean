-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude and OpenAI Codex.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UnitInterval

/-!
# The definitions behind the theorems

This file repeats the definitions of `Challenge.lean` word for word and in the same order.
-/

@[expose] public section

/-! ## Cancellable permutations -/

namespace PetalCyclic

open Finset

/-- The oriented open arc from `x` to `z` contains `y`. The ranks are arranged in cyclic order. -/
def turn (x y z : ℕ) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

variable {α : Type*} [DecidableEq α]

/-- Remove two entries. The names and ranks of the other entries do not change. -/
def cut (S : Finset α) (a b : α) : Finset α := (S.erase a).erase b

/-- The entries `a` and `b` are cyclic neighbours among the entries of `S` in the cyclic order of the
ranks `r`: no pair of other entries of `S` separates them. By `neighbours_iff` this says that one of
the two open arcs between `a` and `b` contains no entry of `S`. -/
def Neighbours (r : α → ℕ) (S : Finset α) (a b : α) : Prop :=
  ∀ u ∈ cut S a b, ∀ v ∈ cut S a b,
    turn (r a) (r u) (r v) ↔ turn (r b) (r u) (r v)

/-- Two different entries of `S` can be removed if they are neighbours in both cyclic orders. -/
def Legal (R : Bool → α → ℕ) (S : Finset α) (a b : α) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∀ i, Neighbours (R i) S a b

/-- Some sequence of exactly `n` removals ends with one entry. -/
def Wins (R : Bool → α → ℕ) (S : Finset α) : ℕ → Prop
  | 0 => S.card = 1
  | n + 1 => ∃ a b, Legal R S a b ∧ Wins R (cut S a b) n

/-- The two orders of a permutation: the position and the height. -/
def ranks {N : ℕ} (w : Equiv.Perm (Fin N)) (i : Bool) (x : Fin N) : ℕ :=
  if i then (w x).val else x.val

/-- The permutation can be reduced to one entry. This is impossible for even `N`. -/
def Cancellable {N : ℕ} (w : Equiv.Perm (Fin N)) : Prop :=
  Wins (ranks w) univ (N / 2)

/-- The number of cancellable permutations of `N` entries. -/
noncomputable def F (N : ℕ) : ℕ := by
  classical
  exact #{w : Equiv.Perm (Fin N) | Cancellable w}

end PetalCyclic

/-! ## The star polygon in the three-sphere -/

namespace PetalAmbient

noncomputable section

/-- The unit sphere in Euclidean four-space. -/
abbrev Sphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A great circle. -/
def greatCircle : Set Sphere := {x | x.val 0 = 0 ∧ x.val 2 = 0}

/-- An ambient isotopy takes `X` onto `Y`: there is a family of homeomorphisms of the whole sphere that
starts at the identity and takes `X` onto `Y` at time one. The family and the family of the inverses
are jointly continuous. -/
def AmbientIsotopic (X Y : Set Sphere) : Prop :=
  ∃ h : unitInterval → Sphere ≃ₜ Sphere,
    Continuous (fun z : unitInterval × Sphere => h z.1 z.2) ∧
    Continuous (fun z : unitInterval × Sphere => (h z.1).symm z.2) ∧
    (∀ x, h 0 x = x) ∧ h 1 '' X = Y

end

end PetalAmbient

namespace CancellablePetal

open PetalCyclic PetalAmbient Real

/-- The angle of tip `i`. From one tip to the next it grows by `2 π (n + 1) / (2 n + 1)`. This is half a
turn plus half of the angle between neighbouring tips, so the `2 n + 1` tips are equally spaced. -/
noncomputable def angle (n i : ℕ) : ℝ := 2 * π * ((i : ℝ) * (n + 1) - n) / (2 * n + 1)

/-- The point over tip `i` at height `h`. The point `(h, x, y)` of three-space is written with
homogeneous coordinates `(1, h, x, y)`. The tips lie on a circle of radius `1 / 2`. -/
noncomputable def vertex (n i h : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, h, (1 + cos (angle n i)) / 2, sin (angle n i) / 2]

/-- The segment between two points of three-space, projected from the origin to the sphere. -/
def side (A B : EuclideanSpace ℝ (Fin 4)) : Set Sphere :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x.val = s • A + t • B}

/-- The star polygon of a permutation. Strand `i` is the horizontal chord from tip `i - 1` to tip `i`
at the height `w i`. A vertical segment over tip `i` joins it to strand `i + 1`. The indices are taken
modulo `2 n + 1`. This is the star presentation of a petal diagram. -/
noncomputable def star {n : ℕ} (w : Equiv.Perm (Fin (2 * n + 1))) : Set Sphere :=
  ⋃ i : Fin (2 * n + 1),
    side (vertex n (i - 1 : Fin (2 * n + 1)) (w i)) (vertex n i (w i)) ∪
      side (vertex n i (w i)) (vertex n i (w (i + 1)))

end CancellablePetal

/-! ## The Airy function -/

namespace Stretched

/-- The factor `3 (3/16)^{1/3}` in front of the zero of the Airy function. -/
noncomputable def airyScale : ℝ := 3 * (3/16) ^ ((1:ℝ)/3)

/-- `A` is a solution of Airy's equation that is positive and bounded on `(a, ∞)` and vanishes at `a`.
The Airy function `Ai` with its largest zero is such a pair. Mathlib does not define `Ai`. -/
structure IsAiry (A : ℝ → ℝ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ 3 A
  equation : ∀ x : ℝ, deriv (deriv A) x = x * A x
  zero : A a = 0
  pos : ∀ x : ℝ, a < x → 0 < A x
  bounded : ∃ C : ℝ, ∀ x : ℝ, a ≤ x → A x ≤ C

end Stretched
