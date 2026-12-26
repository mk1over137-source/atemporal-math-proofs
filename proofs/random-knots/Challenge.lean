-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import Mathlib

/-!
# A limit law for random petal diagrams

The two general theorems and the limit law for the Casson invariant are from Mohan Kolli,
https://hexagonmath.org/2612.08006v1. The paper does not contain `casson_facts` and `casson_trefoil`.
The formula in `mean_casson` is due to Even-Zohar, Hass, Linial and Nowik.

A petal diagram with `2 n + 1` petals is given by a permutation, which says in which order the strands
lie above each other at the center. Even-Zohar, Hass, Linial and Nowik conjectured that a knot
invariant of finite type and order `m`, evaluated on a uniformly random petal diagram and divided by
`n ^ m`, converges in law (arXiv:1411.3308, Conjecture 5).

**The general theorem.** `petal_limit_law` proves the conclusion of this conjecture for every family of
functions with the three properties in `FiniteTypeFacts`. For knot invariants this is a conditional
statement. Knots, isotopy and finite type invariants are not defined here. That the values of an
invariant of finite type and order at most `m` on the star diagrams, the closed polygons with
`2 n + 1` straight strands, have the three properties is known and not proved here.
* `alternating` is the condition that defines order at most `m`, here only for the star diagrams.
* `rotate` is a move of petal diagrams from Adams et al., arXiv:1311.0526, after Definition 2.
* `remove` is a move from Colton, Glover, Hughes and Sandberg, arXiv:1812.08930, Corollary 5.

**The Casson invariant.** For one invariant the three properties are proved. `casson` is the formula of
Polyak and Viro (Internat. Math. Res. Notices 1994, no. 11, 445–453), written out for the star
diagrams as in arXiv:1411.3308, Lemma 8 and Proposition 10. By `casson_facts` it has the three
properties with `m = 2`, so `casson_limit_law` has no hypothesis. That the formula computes the Casson
invariant of the knot is cited and not proved here.
-/

@[expose] public section

namespace Petal

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

/-- A pair of strands. The strands are numbered in the order in which the knot runs through them, and
strand `N - 1` is followed by strand `0`. The pair is a crossing of the star diagram unless the strands
are cyclic neighbours. -/
abbrev Crossing (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- A choice has one bit for every pair. It is `true` if the earlier strand is the upper one. -/
abbrev Choice (N : ℕ) := Crossing N → Bool

/-- Change the crossings in `T`. -/
def flip {N : ℕ} (c : Choice N) (T : Finset (Crossing N)) : Choice N :=
  fun p ↦ if p ∈ T then !c p else c p

/-- The crossing choice of the petal diagram whose strands have the given heights over the center. -/
noncomputable def ofHeights {N : ℕ} (h : Fin N → ℝ) : Choice N := fun p ↦ decide (h p.1.2 < h p.1.1)

/-- If the strands `i` and `i + 1` are removed from `N + 2` strands, then `skip i j` is the former
number of the strand that now has the number `j`. -/
def skip {N : ℕ} (i : ℕ) (j : Fin N) : Fin (N + 2) :=
  if j.1 < i then ⟨j, Nat.lt_add_right 2 j.2⟩ else ⟨j + 2, Nat.add_lt_add_right j.2 2⟩

/-- Three properties of a family of functions of the crossing choices of star diagrams. This is not the
definition of a finite type invariant. If `v` is a knot invariant of finite type and order at most
`m`, and `V n c` is its value on the star diagram with `2 n + 1` strands and the choice `c`, then `V`
has these properties. That is known and not proved here. For one strand `V 0 c` is the value on the
trivial knot. The bits of cyclic neighbours do not change the knot. -/
structure FiniteTypeFacts (m : ℕ) (V : ∀ n, Choice (2 * n + 1) → ℝ) : Prop where
  /-- The alternating sum over the changes of `m + 1` bits is zero. For crossings this is the
  definition of order at most `m`. If one of the bits belongs to cyclic neighbours, the terms cancel
  in pairs. -/
  alternating (n : ℕ) (c : Choice (2 * n + 1)) (S : Finset (Crossing (2 * n + 1)))
    (hS : S.card = m + 1) : ∑ T ∈ S.powerset, (-1) ^ T.card * V n (flip c T) = 0
  /-- The top strand of a petal diagram can be moved to the bottom (arXiv:1311.0526, after
  Definition 2). -/
  rotate (n : ℕ) (h h' : Fin (2 * n + 1) → ℝ) (hh : h.Injective) (i : Fin (2 * n + 1))
    (top : ∀ j ≠ i, h j < h i) (bottom : ∀ j ≠ i, h' i < h' j) (rest : ∀ j ≠ i, h' j = h j) :
    V n (ofHeights h) = V n (ofHeights h')
  /-- Two consecutive strands of neighbouring heights can be removed from a petal diagram
  (arXiv:1812.08930, Corollary 5). -/
  remove (n : ℕ) (h : Fin (2 * n + 3) → ℝ) (hh : h.Injective) (i : ℕ) (hi : i + 1 < 2 * n + 3)
    (between : ∀ j, ¬(h ⟨i, Nat.lt_of_succ_lt hi⟩ < h j ∧ h j < h ⟨i + 1, hi⟩) ∧
      ¬(h ⟨i + 1, hi⟩ < h j ∧ h j < h ⟨i, Nat.lt_of_succ_lt hi⟩)) :
    V (n + 1) (ofHeights h) = V n (ofHeights (h ∘ skip i))

/-- The strands `p < q` cross in the star diagram with `N` strands unless they are cyclic neighbours.
The number `N` is odd in all theorems. For even `N` there is no such diagram. -/
def Crosses (N p q : ℕ) : Prop := p + 1 < q ∧ ¬(p = 0 ∧ q + 1 = N)

/-- The crossings on strand `p` come in four groups. First are the strands `q < p` with `p - q` odd,
then `q > p` with `q - p` even, then `q < p` with `p - q` even, and last `q > p` with `q - p` odd. -/
def group (p q : ℕ) : ℕ :=
  if q < p then if Even (p - q) then 2 else 0 else if Even (q - p) then 1 else 3

/-- Along strand `p` the knot meets strand `q` before strand `r`. In each of the four groups the
numbers of the strands decrease. This is the order in arXiv:1411.3308, Proposition 10. -/
def MeetsBefore (p q r : ℕ) : Prop := group p q < group p r ∨ group p q = group p r ∧ r < q

/-- The knot passes the crossing with strand `q` on strand `p` before the crossing with strand `s` on
strand `r`. -/
def Precedes (p q r s : ℕ) : Prop := p < r ∨ p = r ∧ MeetsBefore p q s

/-- The knot passes the crossing of `p < q` and that of `r < s` alternately, first on strand `p`, then
on `r`, then on `q` and then on `s`. -/
def Linked (p q r s : ℕ) : Prop := Precedes p q r s ∧ Precedes r s q p ∧ Precedes q p s r

instance (N p q : ℕ) : Decidable (Crosses N p q) := by unfold Crosses; infer_instance
instance (p q r : ℕ) : Decidable (MeetsBefore p q r) := by unfold MeetsBefore; infer_instance
instance (p q r s : ℕ) : Decidable (Precedes p q r s) := by unfold Precedes; infer_instance
instance (p q r s : ℕ) : Decidable (Linked p q r s) := by unfold Linked; infer_instance

/-- **The Casson invariant** of the star diagram with crossing choice `c`, by the formula of Polyak and
Viro. The sum is over the pairs of linked crossings `e, f` such that the knot first passes `e` below
and `f` above. The term is the product of the signs of the two crossings. The sign of the crossing of
`p < q` is `(-1) ^ (q - p)` if `p` is the upper strand, up to a factor that is the same for all
crossings, and the opposite otherwise. -/
def casson {N : ℕ} (c : Choice N) : ℤ :=
  ∑ e : Crossing N, ∑ f : Crossing N,
    if Crosses N e.1.1 e.1.2 ∧ Crosses N f.1.1 f.1.2 ∧ Linked e.1.1 e.1.2 f.1.1 f.1.2 ∧
        c e = false ∧ c f = true then
      -(-1) ^ (e.1.1 + e.1.2 + f.1.1 + f.1.2 : ℕ) else 0

variable {m n : ℕ}

/-- The petal diagram of a permutation. -/
noncomputable def petal (π : Equiv.Perm (Fin (2 * n + 1))) : Choice (2 * n + 1) :=
  ofHeights fun i ↦ ((π i : ℕ) : ℝ)

/-- The mean of `f` over all petal diagrams with `2 n + 1` petals. -/
noncomputable def mean (n : ℕ) (f : Choice (2 * n + 1) → ℝ) : ℝ :=
  (∑ π : Equiv.Perm (Fin (2 * n + 1)), f (petal π)) / (2 * n + 1).factorial

end Petal

namespace RandomPetal

open Petal Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

/-- **The limit law.** Let `V` have the three properties with the number `m`. For a uniformly random
petal diagram with `2 n + 1` petals, the law of `V / n ^ m` converges weakly to a probability measure
`μ` on the real line. All moments of `μ` exist, and the moments of `V / n ^ m` converge to them. The
measure is not described further. It is a point mass, for example, if `V` also has the three
properties with `m - 1`. -/
theorem petal_limit_law {m : ℕ} {V : ∀ n, Choice (2 * n + 1) → ℝ} (hV : FiniteTypeFacts m V) :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ mean n fun c ↦ f (V n c / (n : ℝ) ^ m)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure ℝ)))) ∧
      ∀ k : ℕ, Integrable (fun x ↦ x ^ k) (μ : Measure ℝ) ∧
        Tendsto (fun n ↦ mean n fun c ↦ (V n c / (n : ℝ) ^ m) ^ k) atTop
          (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))) := by
  sorry

/-- **The moments are polynomials.** The mean of `V ^ k` over all petal diagrams with `2 n + 1` petals
is a polynomial in `n` of degree at most `k m`. -/
theorem petal_moment_polynomial {m : ℕ} {V : ∀ n, Choice (2 * n + 1) → ℝ} (hV : FiniteTypeFacts m V)
    (k : ℕ) : ∃ P : Polynomial ℝ, P.natDegree ≤ k * m ∧
      ∀ n : ℕ, mean n (fun c ↦ V n c ^ k) = P.eval (n : ℝ) := by
  sorry

/-- **The Casson invariant** has the three properties with `m = 2`. -/
theorem casson_facts : FiniteTypeFacts 2 (fun _ c ↦ (casson c : ℝ)) := by
  sorry

/-- **The limit law for the Casson invariant.** For a uniformly random petal diagram with `2 n + 1`
petals, the law of the Casson invariant divided by `n ^ 2` converges weakly, and all moments converge.
The limit has mean `1 / 24`. It is not a point mass, because the second moment tends to `7 / 960` by
arXiv:1411.3308. That is not proved here. -/
theorem casson_limit_law :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ mean n fun c ↦ f (casson c / (n : ℝ) ^ 2)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure ℝ)))) ∧
      (∀ k : ℕ, Integrable (fun x ↦ x ^ k) (μ : Measure ℝ) ∧
        Tendsto (fun n ↦ mean n fun c ↦ (casson c / (n : ℝ) ^ 2) ^ k) atTop
          (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) ∧
      ∫ x, x ∂(μ : Measure ℝ) = 1 / 24 := by
  sorry

/-- The mean of the Casson invariant over all petal diagrams with `2 n + 1` petals. This formula is due
to Even-Zohar, Hass, Linial and Nowik. -/
theorem mean_casson (n : ℕ) : mean n (fun c ↦ (casson c : ℝ)) = n * (n - 1) / 24 := by
  sorry

/-- The petal diagram with the heights `0, 2, 4, 1, 3` is a trefoil, and its Casson invariant is `1`. -/
theorem casson_trefoil : casson (ofHeights ![0, 2, 4, 1, 3]) = 1 := by
  sorry

end RandomPetal
