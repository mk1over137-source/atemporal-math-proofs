-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude and OpenAI Codex.
module

public import TourCasson
public import TourExamples
public import TourLinking
public import TourKernel

/-!
# Random Hamiltonian cycles of complete graphs in space: the proofs

The statements are those of `Challenge.lean`. The definitions are in `TourDefinitions.lean`, which
repeats those of `Challenge.lean` word for word.
-/

@[expose] public section

namespace KnottedTours

open Equiv MeasureTheory

/-- **One position for all Hamiltonian cycles.** For every straight embedding `x` of the complete graph on
`n ≥ 3` points, one ambient isotopy takes the points and all edges to points `y` in generic position with
their straight edges. In this position the projection of every closed polygon through all points is a knot
diagram. -/
theorem regular_position (n : ℕ) [NeZero n] (hn : 3 ≤ n) (x : Fin n → Space)
    (hx : StraightEmbedding x) : ∃ (H : Isotopy) (y : Fin n → Space),
      (∀ i, H.M 1 (x i) = y i) ∧
      (∀ i j, H.M 1 '' segment ℝ (x i) (x j) = segment ℝ (y i) (y j)) ∧
      GenericPosition y ∧ ∀ ω : Perm (Fin n), RegularDiagram (y ∘ ω) :=
  regular_position' n hn x hx

/-- **The formula of Polyak and Viro on random Hamiltonian cycles.** There are absolute constants
`0 < c` and `C` such that the following holds for all `n ≥ 3` points in generic position. For a uniformly
random order of the points each value of `gauss` has probability at most `C / n ^ 2`, and some value has
probability at least `c / n ^ 2`. -/
theorem gauss_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ y : Fin n → Space,
      GenericPosition y →
        (∀ k : ℤ, share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) ≤ C / (n : ℝ) ^ 2) ∧
        ∃ k : ℤ, c / (n : ℝ) ^ 2 ≤ share fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k :=
  gauss_bounds'

/-- **Explicit bounds for the formula.** For a uniformly random order of `n ≥ 3` points in generic position
each value of `gauss` has probability at most `√(1032696 / (5 n))`. This is less than `1` from `n = 206540`
on. For `n ≥ 16` the probability is less than `1 - 1 / 840`. -/
theorem gauss_explicit (n : ℕ) [NeZero n] (hn : 3 ≤ n) (y : Fin n → Space) (hy : GenericPosition y)
    (k : ℤ) :
    share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) ≤ Real.sqrt (1032696 / (5 * n)) ∧
      (16 ≤ n → share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) < 1 - 1 / 840) :=
  gauss_explicit' n hn y hy k

/-- **The Casson invariant of a random Hamiltonian cycle.** Assume the cited facts `PolyakViro` for the
invariant `a₂`. For every straight embedding of the complete graph on `n ≥ 3` points, each value of `a₂`
is taken by at most a fraction `C / n ^ 2` of the Hamiltonian cycles, and some value by at least a
fraction `c / n ^ 2`. The constants are absolute. -/
theorem casson_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a₂ : Set Space → ℤ, PolyakViro a₂ →
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : Fin n → Space, StraightEmbedding x →
        (∀ k : ℤ, share (fun ω : Perm (Fin n) ↦ a₂ (polygon (x ∘ ω)) = k) ≤ C / (n : ℝ) ^ 2) ∧
        ∃ k : ℤ, c / (n : ℝ) ^ 2 ≤ share fun ω : Perm (Fin n) ↦ a₂ (polygon (x ∘ ω)) = k :=
  casson_bounds'

/-- **Knot types.** Assume that an invariant `a₂` with the cited facts `PolyakViro` exists. For every
straight embedding of the complete graph on `n ≥ 3` points, at most a fraction `C / n ^ 2` of the
Hamiltonian cycles have a given knot type, and at least `n ^ 2 / C` knot types occur. For the trivial
knot this says that at most a fraction `C / n ^ 2` of the cycles are unknotted. -/
theorem knot_types :
    ∃ C : ℝ, 0 < C ∧ ∀ a₂ : Set Space → ℤ, PolyakViro a₂ →
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : Fin n → Space, StraightEmbedding x →
        (∀ K : Set Space,
          share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) ≤ C / (n : ℝ) ^ 2) ∧
        ∃ O : Finset (Perm (Fin n)), (n : ℝ) ^ 2 / C ≤ O.card ∧ ∀ ω ∈ O, ∀ τ ∈ O, ω ≠ τ →
          ¬AmbientIsotopic (polygon (x ∘ ω)) (polygon (x ∘ τ)) :=
  knot_types'

/-- **Explicit bounds for knot types.** Assume that an invariant `a₂` with the cited facts `PolyakViro`
exists. For every straight embedding of the complete graph on `n ≥ 3` points, at most a fraction
`√(1032696 / (5 n))` of the Hamiltonian cycles have a given knot type. For `n ≥ 16` this fraction is less
than `1 - 1 / 840`. For the trivial knot this says that more than one in 840 cycles is knotted. -/
theorem knot_explicit (a₂ : Set Space → ℤ) (ha : PolyakViro a₂) (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (x : Fin n → Space) (hx : StraightEmbedding x) (K : Set Space) :
    share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) ≤
        Real.sqrt (1032696 / (5 * n)) ∧
      (16 ≤ n →
        share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) < 1 - 1 / 840) :=
  knot_explicit' a₂ ha n hn x hx K

/-- The formula gives the known values `1` for the trefoil and `-1` for the figure-eight knot. That the
two polygons are these knots is not proved. -/
theorem examples : RegularDiagram trefoil ∧ gauss trefoil = 1 ∧
    RegularDiagram figureEight ∧ gauss figureEight = -1 :=
  examples'

/-- **The rank of the linking numbers.** For every complete graph with polygonal edges in space some linear
change of coordinates `A` has the property `RegularView`. For every such `A` there are disjoint sets `U`
and `V` of vertices such that the matrix of the linking numbers modulo two of the triangles in `U` with
those in `V`, counted in this projection, has rank at least `(n - 8) / 12`. -/
theorem linking_rank {n : ℕ} (G : PolygonalGraph n) :
    (∃ A : Space ≃ₗ[ℝ] Space, RegularView A G) ∧ ∀ A : Space ≃ₗ[ℝ] Space, RegularView A G →
      ∃ U V : Finset (Fin n), Disjoint U V ∧ n ≤ 12 * (linkingMatrix A G U V).rank + 8 :=
  linking_rank' G

/-- **Infinite rank for random triangles.** Let `μ` be a probability measure on space that gives mass
zero to every plane. The kernel `linkingKernel μ` defines a bounded operator on the real space
`L²(μ × μ)`, and its range has infinite dimension. -/
theorem linking_infinite_rank (μ : Measure Space) [IsProbabilityMeasure μ]
    (h : ∀ f : Space →ₗ[ℝ] ℝ, f ≠ 0 → ∀ b : ℝ, μ {p | f p = b} = 0) :
    ∃ T : Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ),
      (∀ φ : Lp ℝ 2 (μ.prod μ),
        ∀ᵐ e ∂μ.prod μ, T φ e = ∫ f, linkingKernel μ e f * φ f ∂μ.prod μ) ∧
      ¬FiniteDimensional ℝ (LinearMap.range T.toLinearMap) :=
  linking_infinite_rank' μ h

end KnottedTours
