-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude and OpenAI Codex.
module

public import Mathlib

/-!
# Random Hamiltonian cycles of complete graphs in space

Join `n` points of space pairwise by straight segments. If segments without a common end are disjoint
and no point lies on a segment between two others, this is a straight embedding of the complete graph.
A closed polygon through all points is then a knot. Take a uniformly random one. The theorems bound the
probability of each knot type, for every straight embedding. For this they use two known facts about knots
that are cited and not proved here.

**What is assumed.** Mathlib has no knot invariants. The second coefficient `a₂` of the Conway polynomial,
also called the Casson invariant, does not change under ambient isotopy, and Polyak and Viro found a
formula for it as a signed count of pairs of crossings. The hypothesis `PolyakViro` of `casson_bounds`,
`knot_types` and `knot_explicit` states these two facts. The other six theorems do not assume them.

* `regular_position`: one ambient isotopy takes the points and all segments to a generic position, where
  all these polygons project to knot diagrams.
* `gauss_bounds`: in every generic position, for a uniformly random order of the points, each value of the
  signed count has probability at most `C / n ^ 2`, and some value has probability at least `c / n ^ 2`.
* `casson_bounds`, `knot_types`: the same bounds hold for `a₂`. A given knot type has probability at most
  `C / n ^ 2`, and at least `n ^ 2 / C` types occur.
* `gauss_explicit`, `knot_explicit`: weaker bounds with explicit constants. Lean does not compute the
  absolute constants `c` and `C` above. The proof gives a very large `C`.
* `examples`: the signed count on a trefoil and on a figure-eight knot.
* `linking_rank`: in every complete graph with polygonal edges the linking numbers of the triangles have
  large rank.
* `linking_infinite_rank`: fix a directed side of each of two triangles and choose the other two corners at
  random, with a law that gives mass zero to every plane. The mean linking number, as a function of the two
  sides, is a kernel of infinite rank.

**Source.** M. Kolli, Local limits for the Casson invariant and knotting in spatial complete graphs,
https://hexagonmath.org/2612.08551v1, Theorem 1 for straight edges, Theorem 25 for polygonal edges and
Corollary 26. Much of the paper is not in Lean, among it Theorem 1 for curved edges.
-/

@[expose] public section

namespace KnottedTours

open MeasureTheory

/-! ## Straight and polygonal embeddings -/

/-- Euclidean three-space. The diagrams below are projections to the coordinates `0` and `1`, and
coordinate `2` is the height. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The points `x 0, …, x (n-1)` with all straight edges between them form an embedded complete graph:
the points are distinct, no point lies on an edge between two others, and edges without a common end
are disjoint. Hence edges with a common end meet only there. Four points may lie in a plane. -/
structure StraightEmbedding {n : ℕ} (x : Fin n → Space) : Prop where
  injective : Function.Injective x
  vertex_edge (i j k : Fin n) (h : [i, j, k].Nodup) : x i ∉ segment ℝ (x j) (x k)
  edge_edge (i j k l : Fin n) (h : [i, j, k, l].Nodup) :
    Disjoint (segment ℝ (x i) (x j)) (segment ℝ (x k) (x l))

/-- The closed polygon with the corners `y 0, y 1, …, y (n-1)` in this order. The index `i + 1` is
cyclic. If `ω` is an order of the points, then `polygon (x ∘ ω)` is a Hamiltonian cycle. -/
def polygon {n : ℕ} [NeZero n] (y : Fin n → Space) : Set Space :=
  ⋃ i, segment ℝ (y i) (y (i + 1))

/-- An ambient isotopy: homeomorphisms `M t` of space for `0 ≤ t ≤ 1`, continuous in `t` and the point
together, with inverses that are also continuous in both, and `M 0` is the identity. -/
structure Isotopy where
  M : unitInterval → Space ≃ₜ Space
  continuous : Continuous fun p : unitInterval × Space ↦ M p.1 p.2
  continuous_symm : Continuous fun p : unitInterval × Space ↦ (M p.1).symm p.2
  start (p : Space) : M 0 p = p

/-- Some ambient isotopy takes `U` onto `V`. For knots this means the same knot type. -/
def AmbientIsotopic (U V : Set Space) : Prop := ∃ H : Isotopy, H.M 1 '' U = V

/-! ## Crossings of a projection -/

/-- The determinant of the first two coordinates. -/
def det (u v : Space) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The projections of the lines `p q` and `r s` meet below or above the point `p + t (q - p)`, where
`t = time p q r s`. If the projections are parallel, this is `0` by convention. -/
noncomputable def time (p q r s : Space) : ℝ := det (r - p) (s - r) / det (q - p) (s - r)

/-- The projections of the segments `p q` and `r s` cross at an interior point of both. -/
def Crosses (p q r s : Space) : Prop :=
  time p q r s ∈ Set.Ioo 0 1 ∧ time r s p q ∈ Set.Ioo 0 1

/-- The height of the line `p q` at the crossing with the line `r s`. -/
noncomputable def height (p q r s : Space) : ℝ := p 2 + time p q r s * (q 2 - p 2)

open scoped Classical in
/-- The sign of the crossing if the segment from `p` to `q` passes over the segment from `r` to `s`,
and `0` otherwise. The sign is `1` if a left turn of less than half a turn takes the direction of the
upper segment to that of the lower one, and `-1` if it is a right turn. -/
noncomputable def overSign (p q r s : Space) : ℤ :=
  if Crosses p q r s ∧ height r s p q < height p q r s then
    if 0 < det (q - p) (s - r) then 1 else -1
  else 0

/-! ## The Casson invariant of a polygon -/

/-- The projection of the closed polygon is a knot diagram: no three corners lie on a line in the
projection, the two sides at a crossing have different heights there, and no three sides cross in one
point. Then the polygon does not meet itself. -/
structure RegularDiagram {n : ℕ} [NeZero n] (y : Fin n → Space) : Prop where
  corners (i j k : Fin n) (h : [i, j, k].Nodup) : det (y j - y i) (y k - y i) ≠ 0
  heights (i j : Fin n) (h : Crosses (y i) (y (i + 1)) (y j) (y (j + 1))) :
    height (y i) (y (i + 1)) (y j) (y (j + 1)) ≠ height (y j) (y (j + 1)) (y i) (y (i + 1))
  triple (i j k : Fin n) (hjk : j ≠ k) (hj : Crosses (y i) (y (i + 1)) (y j) (y (j + 1)))
    (hk : Crosses (y i) (y (i + 1)) (y k) (y (k + 1))) :
    time (y i) (y (i + 1)) (y j) (y (j + 1)) ≠ time (y i) (y (i + 1)) (y k) (y (k + 1))

/-- The points are in generic position for the projection: the lines through two different pairs of points
have projections that are not parallel, and no four points lie in a plane. In particular no three points
lie on a line in the projection. Three edges may cross in one point of the projection. A polygon with
such a crossing has no knot diagram, and `gauss` can then depend on the first corner and differ from `a₂`. -/
structure GenericPosition {n : ℕ} (y : Fin n → Space) : Prop where
  lines (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) (h : ¬(i = k ∧ j = l)) (h' : ¬(i = l ∧ j = k)) :
    det (y j - y i) (y l - y k) ≠ 0
  planes (i j k l : Fin n) (h : [i, j, k, l].Nodup) : AffineIndependent ℝ ![y i, y j, y k, y l]

/-- Running through the polygon from `y 0`, one meets the crossing with side `k` on side `i` before the
crossing with side `l` on side `j`. Side `i` goes from `y i` to `y (i + 1)`. -/
def Before {n : ℕ} [NeZero n] (y : Fin n → Space) (i k j l : Fin n) : Prop :=
  i < j ∨ i = j ∧
    time (y i) (y (i + 1)) (y k) (y (k + 1)) < time (y j) (y (j + 1)) (y l) (y (l + 1))

open scoped Classical in
/-- **The formula of Polyak and Viro** for the second coefficient `a₂` of the Conway polynomial, which
is the Casson invariant of the knot. Run through the polygon once, starting at `y 0`. The sum is over pairs
of crossings that are passed alternately, on the sides `i, j, k, l` in this order. The first crossing is
passed below, on side `i`, and then above, on side `k`. The second is passed above, on side `j`, and then
below, on side `l`. The term is the product of the two signs. -/
noncomputable def gauss {n : ℕ} [NeZero n] (y : Fin n → Space) : ℤ :=
  ∑ i, ∑ j, ∑ k, ∑ l, if Before y i k j l ∧ Before y j l k i ∧ Before y k i l j then
    overSign (y k) (y (k + 1)) (y i) (y (i + 1)) * overSign (y j) (y (j + 1)) (y l) (y (l + 1)) else 0

/-- Two known facts about the second coefficient `a₂` of the Conway polynomial. They are cited and not
proved here. First, `a₂` is an invariant: it does not change under ambient isotopy and does not depend on
the direction of the knot. Second, on closed polygons whose projection is a knot diagram it is given by the
formula of Polyak and Viro (stated in Internat. Math. Res. Notices 1994, no. 11, 445–453, and proved in
J. Knot Theory Ramifications 10 (2001), 711–738). On sets that are not tame knots `a₂` may be set to `0`. -/
structure PolyakViro (a₂ : Set Space → ℤ) : Prop where
  isotopy (U V : Set Space) (h : AmbientIsotopic U V) : a₂ U = a₂ V
  formula (n : ℕ) [NeZero n] (hn : 3 ≤ n) (y : Fin n → Space) (hy : RegularDiagram y) :
    a₂ (polygon y) = gauss y

open scoped Classical in
/-- The fraction of the `n!` orders of the points that have the property `P`. A closed polygon through
all points with a direction comes from `n` orders, so for a property of the directed polygon this is
also the fraction of the `(n-1)!` directed Hamiltonian cycles. -/
noncomputable def share {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) : ℝ :=
  (Finset.univ.filter P).card / (n.factorial : ℝ)

/-! ## Linking numbers of triangles -/

/-- The sides of a polygonal arc, from its list of corners. -/
def sides (c : List Space) : List (Space × Space) := c.zip c.tail

/-- A complete graph on `n` points of space with polygonal edges. The list `edge i j` has the corners of
the edge from `x i` to `x j`, with both ends. Edges without a common end are disjoint. An embedded graph
has two more properties, which the theorem does not need: no edge meets itself, and edges with a common
end meet only there. -/
structure PolygonalGraph (n : ℕ) where
  x : Fin n → Space
  injective : Function.Injective x
  edge : Fin n → Fin n → List Space
  first (i j : Fin n) (h : i ≠ j) : (edge i j).head? = some (x i)
  last (i j : Fin n) (h : i ≠ j) : (edge i j).getLast? = some (x j)
  reverse (i j : Fin n) (h : i ≠ j) : edge j i = (edge i j).reverse
  corners (i j : Fin n) (h : i ≠ j) : (edge i j).IsChain (· ≠ ·)
  disjoint (i j k l : Fin n) (h : [i, j, k, l].Nodup) (s t : Space × Space)
    (hs : s ∈ sides (edge i j)) (ht : t ∈ sides (edge k l)) :
    Disjoint (segment ℝ s.1 s.2) (segment ℝ t.1 t.2)

/-- All corners of the edges. The points `x i` are among them if there are at least two. -/
def PolygonalGraph.points {n : ℕ} (G : PolygonalGraph n) : Set Space :=
  {p | ∃ i j, i ≠ j ∧ p ∈ G.edge i j}

/-- The linear map `A` turns the graph into a position with a regular projection: different corners get
different first coordinates, and a corner lies on the segment between two corners if this is so in the
projection. For corners this is stricter than the usual notion of a regular projection. Three edges may
cross in one point. -/
structure RegularView {n : ℕ} (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) : Prop where
  first (p q : Space) (hp : p ∈ G.points) (hq : q ∈ G.points) (h : A p 0 = A q 0) : p = q
  corner (p q r w : Space) (hp : p ∈ G.points) (hq : q ∈ G.points) (hr : r ∈ G.points)
    (hw : w ∈ segment ℝ p q) (h₀ : A w 0 = A r 0) (h₁ : A w 1 = A r 1) : w = r

/-- **The linking number modulo two** of the triangles with the vertices `S` and `T`, for disjoint sets
of three vertices: the parity of the number of crossings at which a side of the first triangle passes
over a side of the second, in the projection of `A` applied to the graph. -/
noncomputable def linking {n : ℕ} (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n)
    (S T : Finset (Fin n)) : ZMod 2 :=
  ∑ e ∈ (S ×ˢ S).filter fun e ↦ e.1 < e.2, ∑ f ∈ (T ×ˢ T).filter fun f ↦ f.1 < f.2,
    ((sides (G.edge e.1 e.2)).map fun s ↦ ((sides (G.edge f.1 f.2)).map fun t ↦
      (overSign (A s.1) (A s.2) (A t.1) (A t.2) : ZMod 2)).sum).sum

/-- The matrix of these linking numbers. The rows are the triangles with vertices in `U` and the columns
those with vertices in `V`. -/
noncomputable def linkingMatrix {n : ℕ} (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n)
    (U V : Finset (Fin n)) :
    Matrix {S : Finset (Fin n) // S.card = 3 ∧ S ⊆ U} {T : Finset (Fin n) // T.card = 3 ∧ T ⊆ V}
      (ZMod 2) :=
  Matrix.of fun S T ↦ linking A G S T

/-- **The linking number** of the straight triangles with the corners `u 0, u 1, u 2` and
`v 0, v 1, v 2`, directed in this order: the sum of the signs of the crossings at which the first passes
over the second. For almost all triples of corners the projection is regular and this is the linking
number. -/
noncomputable def triangleLinking (u v : Fin 3 → Space) : ℤ :=
  ∑ i, ∑ j, overSign (u i) (u (i + 1)) (v j) (v (j + 1))

/-- The kernel `K (e, f)` for two directed segments `e` and `f`. A random point with law `μ` closes `e`
to a triangle, and an independent one closes `f`. Then `K (e, f)` is the mean of the linking number. -/
noncomputable def linkingKernel (μ : Measure Space) (e f : Space × Space) : ℝ :=
  ∫ z : Space × Space, (triangleLinking ![e.1, e.2, z.1] ![f.1, f.2, z.2] : ℝ) ∂μ.prod μ

/-! ## Two examples -/

/-- The corners of a trefoil knot with six sides. -/
noncomputable def trefoil : Fin 6 → Space :=
  ![!₂[1, -3, 0], !₂[1, -1, -1], !₂[-2, 1, -1], !₂[2, -2, -3], !₂[0, -3, 2], !₂[-1, 2, -2]]

/-- The corners of a figure-eight knot with seven sides. -/
noncomputable def figureEight : Fin 7 → Space :=
  ![!₂[4, -2, 2], !₂[-1, 1, -3], !₂[1, -2, 4], !₂[3, -1, 0], !₂[2, -1, 3], !₂[-3, 0, -3],
    !₂[-3, 1, 1]]

end KnottedTours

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
      GenericPosition y ∧ ∀ ω : Perm (Fin n), RegularDiagram (y ∘ ω) := by
  sorry

/-- **The formula of Polyak and Viro on random Hamiltonian cycles.** There are absolute constants
`0 < c` and `C` such that the following holds for all `n ≥ 3` points in generic position. For a uniformly
random order of the points each value of `gauss` has probability at most `C / n ^ 2`, and some value has
probability at least `c / n ^ 2`. -/
theorem gauss_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ y : Fin n → Space,
      GenericPosition y →
        (∀ k : ℤ, share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) ≤ C / (n : ℝ) ^ 2) ∧
        ∃ k : ℤ, c / (n : ℝ) ^ 2 ≤ share fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k := by
  sorry

/-- **Explicit bounds for the formula.** For a uniformly random order of `n ≥ 3` points in generic position
each value of `gauss` has probability at most `√(1032696 / (5 n))`. This is less than `1` from `n = 206540`
on. For `n ≥ 16` the probability is less than `1 - 1 / 840`. -/
theorem gauss_explicit (n : ℕ) [NeZero n] (hn : 3 ≤ n) (y : Fin n → Space) (hy : GenericPosition y)
    (k : ℤ) :
    share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) ≤ Real.sqrt (1032696 / (5 * n)) ∧
      (16 ≤ n → share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) < 1 - 1 / 840) := by
  sorry

/-- **The Casson invariant of a random Hamiltonian cycle.** Assume the cited facts `PolyakViro` for the
invariant `a₂`. For every straight embedding of the complete graph on `n ≥ 3` points, each value of `a₂`
is taken by at most a fraction `C / n ^ 2` of the Hamiltonian cycles, and some value by at least a
fraction `c / n ^ 2`. The constants are absolute. -/
theorem casson_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a₂ : Set Space → ℤ, PolyakViro a₂ →
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : Fin n → Space, StraightEmbedding x →
        (∀ k : ℤ, share (fun ω : Perm (Fin n) ↦ a₂ (polygon (x ∘ ω)) = k) ≤ C / (n : ℝ) ^ 2) ∧
        ∃ k : ℤ, c / (n : ℝ) ^ 2 ≤ share fun ω : Perm (Fin n) ↦ a₂ (polygon (x ∘ ω)) = k := by
  sorry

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
          ¬AmbientIsotopic (polygon (x ∘ ω)) (polygon (x ∘ τ)) := by
  sorry

/-- **Explicit bounds for knot types.** Assume that an invariant `a₂` with the cited facts `PolyakViro`
exists. For every straight embedding of the complete graph on `n ≥ 3` points, at most a fraction
`√(1032696 / (5 n))` of the Hamiltonian cycles have a given knot type. For `n ≥ 16` this fraction is less
than `1 - 1 / 840`. For the trivial knot this says that more than one in 840 cycles is knotted. -/
theorem knot_explicit (a₂ : Set Space → ℤ) (ha : PolyakViro a₂) (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (x : Fin n → Space) (hx : StraightEmbedding x) (K : Set Space) :
    share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) ≤
        Real.sqrt (1032696 / (5 * n)) ∧
      (16 ≤ n →
        share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) < 1 - 1 / 840) := by
  sorry

/-- The formula gives the known values `1` for the trefoil and `-1` for the figure-eight knot. That the
two polygons are these knots is not proved. -/
theorem examples : RegularDiagram trefoil ∧ gauss trefoil = 1 ∧
    RegularDiagram figureEight ∧ gauss figureEight = -1 := by
  sorry

/-- **The rank of the linking numbers.** For every complete graph with polygonal edges in space some linear
change of coordinates `A` has the property `RegularView`. For every such `A` there are disjoint sets `U`
and `V` of vertices such that the matrix of the linking numbers modulo two of the triangles in `U` with
those in `V`, counted in this projection, has rank at least `(n - 8) / 12`. -/
theorem linking_rank {n : ℕ} (G : PolygonalGraph n) :
    (∃ A : Space ≃ₗ[ℝ] Space, RegularView A G) ∧ ∀ A : Space ≃ₗ[ℝ] Space, RegularView A G →
      ∃ U V : Finset (Fin n), Disjoint U V ∧ n ≤ 12 * (linkingMatrix A G U V).rank + 8 := by
  sorry

/-- **Infinite rank for random triangles.** Let `μ` be a probability measure on space that gives mass
zero to every plane. The kernel `linkingKernel μ` defines a bounded operator on the real space
`L²(μ × μ)`, and its range has infinite dimension. -/
theorem linking_infinite_rank (μ : Measure Space) [IsProbabilityMeasure μ]
    (h : ∀ f : Space →ₗ[ℝ] ℝ, f ≠ 0 → ∀ b : ℝ, μ {p | f p = b} = 0) :
    ∃ T : Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ),
      (∀ φ : Lp ℝ 2 (μ.prod μ),
        ∀ᵐ e ∂μ.prod μ, T φ e = ∫ f, linkingKernel μ e f * φ f ∂μ.prod μ) ∧
      ¬FiniteDimensional ℝ (LinearMap.range T.toLinearMap) := by
  sorry

end KnottedTours
