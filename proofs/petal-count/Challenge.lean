-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude and OpenAI Codex.
module

public import Mathlib

/-!
# Counting cancellable petal permutations

A petal diagram of a knot with `N = 2 n + 1` petals is given by a permutation of `N` heights, read
cyclically. Two strands that are cyclic neighbours in the diagram and also have cyclically
neighbouring heights can be removed without changing the knot. For heights that differ by one this is
Corollary 5 of Colton, Glover, Hughes and Sandberg, arXiv:1812.08930. The lowest and the highest
strand count as neighbours too, because the top strand can be moved to the bottom (arXiv:1311.0526,
after Definition 2). After a removal the remaining strands and heights close up. A permutation is
**cancellable** if some sequence of such removals ends with one strand. A cancellable permutation
gives the unknot. The converse is false (arXiv:1208.5742, Section 5), which is not proved here.
Even-Zohar asked in 2018 for the number of cancellable permutations.

`F N` is this number. The theorems concern `F` for every odd size:

* `values` and `recurrence`: the first seven values and an exact recurrence.
* `growth` and `finite_bound`: `(F (2 n + 1) / n!) ^ (1 / n)` tends to `27`, with a bound for every `n`.
* `stretched_exponential`: `log (F (2 n + 1) / (27 ^ n n!)) / n ^ (1 / 3)` tends to
  `3 (3 / 16) ^ (1 / 3) a`, where `a = -2.3381...` is the largest zero of the Airy function.
* `explicit_bounds`: bounds of this form with explicit constants for every `n`.
* `star_circle` and `cancellable_unknot`: for at least three entries the star polygon of a permutation is
  an embedded circle in the three-sphere, and it is unknotted if the permutation is cancellable. So for a
  uniformly random permutation of `N` entries it is unknotted with probability at least `F N / N!`.

Mathlib has no Airy function. `IsAiry A a` says that `A` solves `A'' = x A`, vanishes at `a` and is
positive and bounded to the right of `a`. By `airy_exists` there is such a pair, and by `airy_unique`
it determines `a`, and `A` up to a positive factor. The function `Ai` with its largest zero is such a
pair. This last fact is standard and not proved here. That the star polygon is the knot of the petal
diagram, or its mirror image, is also standard and not proved here (arXiv:1411.3308, Figure 4).
Nothing here bounds the number of all permutations that give the unknot from above.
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

/-! ## The theorems -/

namespace CancellablePetal

open Finset PetalCyclic PetalAmbient Stretched Filter
open scoped Topology PowerSeries

/-- The meaning of `Neighbours`: one of the two open arcs between `a` and `b` contains no other entry
of `S`. -/
theorem neighbours_iff {α : Type*} [DecidableEq α] {r : α → ℕ} (hr : Function.Injective r)
    (S : Finset α) {a b : α} (hne : a ≠ b) :
    Neighbours r S a b ↔
      (∀ u ∈ cut S a b, ¬turn (r a) (r u) (r b)) ∨
      (∀ u ∈ cut S a b, ¬turn (r b) (r u) (r a)) := by
  sorry

/-- **The first values.** -/
theorem values : F 1 = 1 ∧ F 3 = 6 ∧ F 5 = 110 ∧ F 7 = 3934 ∧ F 9 = 223470 ∧
    F 11 = 17896406 ∧ F 13 = 1871944750 := by
  sorry

/-- **The recurrence.** Let `Φ = x (1 + x²) / (1 - x²)` and `Ψ = 2 x² / (1 - x²)`. For odd `N ≥ 3`

`2 N = ∑_{t=1}^N (-1)^(N-t) (N² / t²) ∑_{s odd} C(t,s) (t! / s!) F_s [x^N] Φ^s Ψ^(t-s)`.

The term with `t = N` is `F N`, so this determines `F N` from the values at smaller odd numbers. -/
theorem recurrence (N : ℕ) (h : 3 ≤ N) (odd : Odd N) (Φ Ψ : ℤ⟦X⟧)
    (hΦ : Φ * (1 - PowerSeries.X ^ 2) = PowerSeries.X * (1 + PowerSeries.X ^ 2))
    (hΨ : Ψ * (1 - PowerSeries.X ^ 2) = 2 * PowerSeries.X ^ 2) :
    (2 : ℚ) * N = ∑ t ∈ Icc 1 N, (-1 : ℚ) ^ (N - t) * ((N : ℚ) ^ 2 / (t : ℚ) ^ 2 *
      ∑ s ∈ range (t + 1) with Odd s, (t.choose s : ℚ) * ((t.factorial : ℚ) / s.factorial) * F s *
        (PowerSeries.coeff N (Φ ^ s * Ψ ^ (t - s)) : ℤ)) := by
  sorry

/-- **The growth rate** is `27`. -/
theorem growth :
    Tendsto (fun n : ℕ => ((F (2 * n + 1) : ℝ) / n.factorial) ^ ((n : ℝ)⁻¹)) atTop (𝓝 27) := by
  sorry

/-- A bound with binomial coefficients for every `n`. -/
theorem finite_bound (n : ℕ) :
    F (2 * n + 1) ≤ (2 * n + 1) * 4 ^ n * n.factorial * (3 * n).choose n ∧
      (2 * n + 1) * 4 ^ n * n.factorial * (3 * n).choose n ≤ (2 * n + 1) * 27 ^ n * n.factorial := by
  sorry

/-- There is a solution of Airy's equation as in `IsAiry`, and its zero is `-2.3381...`. -/
theorem airy_exists : ∃ (A : ℝ → ℝ) (a : ℝ), IsAiry A a ∧ -2.33811 < a ∧ a < -2.3381 := by
  sorry

/-- Two solutions as in `IsAiry` have the same zero and differ by a positive factor. -/
theorem airy_unique {A B : ℝ → ℝ} {a b : ℝ} (hA : IsAiry A a) (hB : IsAiry B b) :
    a = b ∧ ∃ c : ℝ, 0 < c ∧ ∀ x, B x = c * A x := by
  sorry

/-- **The constant of the stretched exponential.** The number `F (2 n + 1)` is
`27 ^ n n! exp (K a n ^ (1 / 3) + o (n ^ (1 / 3)))` with `K = 3 (3 / 16) ^ (1 / 3)` and the largest zero
`a` of the Airy function. The constant `K a` is `-4.0147`, rounded to four decimals. -/
theorem stretched_exponential {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) :
    Tendsto (fun n : ℕ => Real.log ((F (2 * n + 1) : ℝ) / (27 ^ n * n.factorial)) /
      (n : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 (airyScale * a)) ∧
    -4.01473 < airyScale * a ∧ airyScale * a < -4.01468 := by
  sorry

/-- **Explicit bounds for every `n`.** The exponent `6 log 2 / log (3 / 2)` is about `10.257`. The
constants `20` and `2` are not optimal. -/
theorem explicit_bounds (n : ℕ) :
    (2 * n + 1 : ℝ) ^ (1 - 6 * Real.log 2 / Real.log (3 / 2)) *
        (27 ^ n * n.factorial * Real.exp (-20 * (n : ℝ) ^ ((1 : ℝ) / 3))) ≤ F (2 * n + 1) ∧
      (F (2 * n + 1) : ℝ) ≤ 3 * Real.exp 6 * (2 * n + 1) ^ 2 * 27 ^ n * n.factorial *
        Real.exp (-2 * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

/-- The star polygon of a permutation of at least three entries is an embedded circle. -/
theorem star_circle {n : ℕ} (hn : n ≠ 0) (w : Equiv.Perm (Fin (2 * n + 1))) :
    ∃ f : Circle → Sphere, Topology.IsEmbedding f ∧ Set.range f = star w := by
  sorry

/-- **Cancellable permutations give the unknot.** An ambient isotopy of the three-sphere takes the star
polygon of a cancellable permutation of at least three entries onto a great circle. For one entry the
star polygon is a point. -/
theorem cancellable_unknot {n : ℕ} (hn : n ≠ 0) {w : Equiv.Perm (Fin (2 * n + 1))}
    (hw : Cancellable w) : AmbientIsotopic (star w) greatCircle := by
  sorry

end CancellablePetal
