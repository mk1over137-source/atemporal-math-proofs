# Random Hamiltonian cycles of complete graphs in space

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Paper](https://hexagonmath.org/2612.08551v1) · [Zenodo archive](https://doi.org/10.5281/zenodo.25661223) · Lean 4.37.1 · Apache 2.0

Take $n$ points in space and join every two of them by a straight segment. Suppose that segments without a common end do not meet and that no point lies on a segment between two others. This is a straight embedding of the complete graph $K_n$. A Hamiltonian cycle passes through every point once and returns to its start. It is a closed polygon, and for $n\ge3$ it is a knot. This project bounds the probability that a uniformly random Hamiltonian cycle has a given knot type. The bounds hold for every straight embedding and use two cited facts about knots that are not proved in Lean.

The tool is the second coefficient $a_2$ of the Conway polynomial, also called the Casson invariant of the knot. Polyak and Viro stated in 1994, and proved in a paper of 2001, that $a_2$ is a signed count of certain pairs of crossings in any diagram of the knot.

## What is proved

[Challenge.lean](Challenge.lean) contains the definitions and nine statements with Mathlib as the only import. [Solution.lean](Solution.lean) contains the proofs. [comparator.json](comparator.json) selects all nine.

These six have no hypothesis from knot theory:

| Name in `KnottedTours` | What it says |
| --- | --- |
| `regular_position` | One ambient isotopy takes the points and all segments to a generic position where every Hamiltonian cycle projects to a knot diagram. |
| `gauss_bounds` | In every generic position, for a uniformly random order of the points, each value of the signed count of Polyak and Viro has probability at most $C/n^2$, and some value has probability at least $c/n^2$. |
| `gauss_explicit` | In every generic position, for a uniformly random order of the points, each value of the signed count has probability at most $\sqrt{1032696/(5n)}$, and less than $1-1/840$ for $n\ge16$. |
| `examples` | The signed count is $1$ on a trefoil with six sides and $-1$ on a figure-eight knot with seven sides. |
| `linking_rank` | The edges may be polygonal arcs, as long as edges without a common end do not meet. There are disjoint sets $U$ and $V$ of vertices such that the linking numbers modulo two of the triangles in $U$ with those in $V$ form a matrix of rank at least $(n-8)/12$. |
| `linking_infinite_rank` | Fix one directed side $e$ of a triangle and one directed side $f$ of another, and choose the two third corners independently with law $\mu$. Let $K(e,f)$ be the mean linking number. If $\mu$ gives mass zero to every plane, then $K$ is the kernel of a bounded operator on $L^2(\mu\times\mu)$ of infinite rank. |

These three assume the two cited facts, in the form of the hypothesis `PolyakViro`:

| Name in `KnottedTours` | What it says for every straight embedding |
| --- | --- |
| `casson_bounds` | Each value of $a_2$ has probability at most $C/n^2$, and some value has probability at least $c/n^2$. |
| `knot_types` | Each knot type, the trivial one included, has probability at most $C/n^2$. At least $n^2/C$ knot types occur. |
| `knot_explicit` | Each knot type has probability at most $\sqrt{1032696/(5n)}$, and less than $1-1/840$ for $n\ge16$. |

The constants $c$ and $C$ are absolute: they depend neither on $n$ nor on the points.

## What is not proved

* **The two facts about $a_2$.** Mathlib has no knot invariants. The structure `PolyakViro` states what is used. First, $a_2$ is an invariant: it does not change under ambient isotopy and does not depend on the direction of the knot. This is classical. Second, on closed polygons whose projection is a knot diagram it equals the signed count. This formula is Theorem 1 of M. Polyak and O. Viro, *Gauss diagram formulas for Vassiliev invariants*, Internat. Math. Res. Notices 1994, no. 11, 445–453. The proof is in their paper *On the Casson knot invariant*, J. Knot Theory Ramifications 10 (2001), 711–738, [arXiv:math/9903158](https://arxiv.org/abs/math/9903158), Theorem 1.A.
* **The signed count as an invariant.** For polygons that project to knot diagrams, the count has the same value on isotopic polygons and does not depend on the starting corner. This follows from the two cited facts and is not proved in Lean. In a generic position three sides may cross in one point of the projection. For such a polygon the count can depend on the starting corner and differ from $a_2$. The theorems `gauss_bounds` and `gauss_explicit` hold there too, for a random order of the points.
* **The size of the constants.** The proof gives a very large $C$, so the bound $C/n^2$ says something only for extremely large $n$. The explicit bound $\sqrt{1032696/(5n)}$ is below one from $n=206540$ on. The paper has sharper explicit bounds that are not in Lean.
* **The names of the two examples.** Lean checks that the two polygons project to knot diagrams and evaluates the count. That they are a trefoil and a figure-eight knot is not proved. The values agree with the known values of $a_2$.
* **The linking number as an invariant.** It is defined by the classical count of overcrossings in a projection. That it does not depend on the projection is standard and not proved here. `linking_rank` holds in every projection with the property `RegularView` defined below.
* **The rest of the paper.** The [paper](https://hexagonmath.org/2612.08551v1) proves on paper the upper bound $C/n^2$ for all tame embeddings of $K_n$, a smaller bound for knot types, local limit theorems for random polygons, petal diagrams and grid diagrams, and sharper explicit bounds. No specialist has read the paper.

## Definitions

* `share P` is the fraction of the $n!$ orders of the points with the property $P$. A closed polygon through all points with a direction comes from $n$ orders, one for each starting point. For a property of the polygon, `share` is therefore also the fraction of the Hamiltonian cycles.
* `AmbientIsotopic U V` asks for homeomorphisms $h_t$ of space, $0\le t\le1$, such that $h_0$ is the identity and $h_1$ takes $U$ onto $V$. Both $h_t(x)$ and $h_t^{-1}(x)$ must be continuous in $t$ and $x$ together. This is the usual notion. Mirror images count as different types unless an isotopy joins them.
* `RegularDiagram y` says that the projection of the polygon to the first two coordinates is a knot diagram: no three corners on a line, different heights at every crossing, and no three sides through one point.
* `GenericPosition y` says that the lines through two different pairs of points have projections that are not parallel, and that no four points lie in a plane. Three segments may still cross in one point of the projection. A polygon with such a crossing has no knot diagram. The position given by `regular_position` has no such crossing on any Hamiltonian cycle.
* `gauss y` is the signed count. Run through the polygon once, starting at the corner `y 0`. The count is the sum of $\varepsilon_1\varepsilon_2$ over the pairs of crossings that are passed alternately and, from this start, in the order under, over, over, under. Here $\varepsilon_1$ and $\varepsilon_2$ are the signs of the two crossings, which are found with determinants of the coordinates.
* `PolygonalGraph n` is a complete graph whose edges are polygonal arcs. Only edges without a common end are required to be disjoint, so the theorem covers more than embedded graphs.
* `RegularView A G` says that after the coordinate change $A$ different corners of the edges have different first coordinates, and that a corner projects onto the segment between two corners only if it lies on that segment. For corners this is stricter than the usual notion of a regular projection. Triple points are allowed. Such an $A$ always exists.

[TourDefinitions.lean](TourDefinitions.lean) repeats these definitions word for word. [TourBridge.lean](TourBridge.lean) identifies the crossings and the signed count with those that the proofs use. [TourRegular.lean](TourRegular.lean) and [TourCasson.lean](TourCasson.lean) do this for the embeddings, isotopies and positions, [TourLinking.lean](TourLinking.lean) for the linking numbers and [TourKernel.lean](TourKernel.lean) for the kernel.

## Proof route

1. **One projection for all cycles.** A small motion of space puts the points into general position and carries every segment along. A shear then makes the projection regular for all $(n-1)!$ cycles at once (the files `Camera*` and `Graph*`).
2. **Linked triangles.** Six points always contain two linked triangles. This is the theorem of Conway and Gordon, and it is proved here for polygonal edges by counting crossings (the files `LinkParity*`). A Schur complement argument turns it into `linking_rank` ([TriangleRank.lean](TriangleRank.lean), [TourLinking.lean](TourLinking.lean)).
3. **Exchanges.** At each of four places of the cycle take two orders of a few points. The alternating sum of the signed count over the 16 choices is a product of two linking numbers (the files `Exchange`, `CassonGauss*` and `EightTrials*`). By step 2 many such products are not zero (the files `Minor*`). A count of independent places already gives the explicit bounds ([FiniteAtoms.lean](FiniteAtoms.lean), [CassonGaussTour.lean](CassonGaussTour.lean)).
4. **Upper bound.** Repeated use of the Cauchy–Schwarz inequality bounds the characteristic function of the signed count (the files `Shuffle*` and `Trigap*`). The frequencies where it is large are counted by a packing argument (the files `Dyadic*`). Fourier inversion gives $C/n^2$ (the files `Sharp*`).
5. **Lower bound.** The second moment of the signed count is at most a constant times $n^4$, so some window of length of order $n^2$ carries at least half of the mass (the files `Run*`).
6. **From the count to knots.** [TourCasson.lean](TourCasson.lean) applies the hypothesis `PolyakViro`. Cycles of one knot type have one value of $a_2$.
7. **Infinite rank.** An operator of finite rank would bound the rank in step 2 for a random sample of the points ([InfiniteRank.lean](InfiniteRank.lean), [KernelRank.lean](KernelRank.lean)). The sample is almost surely in general position, so step 2 applies to it ([PlaneNull.lean](PlaneNull.lean), [PlaneNullCross.lean](PlaneNullCross.lean)). [TourKernel.lean](TourKernel.lean) deduces `linking_infinite_rank`.

## Relation to earlier work

Conway and Gordon proved in 1983 that every embedding of $K_7$ contains a knotted Hamiltonian cycle and that every embedding of $K_6$ contains two linked triangles. Blain, Bowlin, Foisy, Hendricks and LaCombe (2007) showed that for $n\ge9$ at least $1/2520$ of the Hamiltonian cycles of $K_n$ are knotted in every embedding, and Hirano (2010) improved this to $1/840$. The fraction $1/840$ in `knot_explicit` is therefore not new for the trivial knot. Morishita and Nikkuni ([arXiv:1807.02805](https://arxiv.org/abs/1807.02805)) computed the sum of $a_2$ over the Hamiltonian cycles of a straight embedding. For $a_2$, the formula for the alternating sum in step 3 is, up to sign, an identity of Taniyama and Yasuhara (2001).

Even-Zohar, Hass, Linial and Nowik ([arXiv:1706.06571](https://arxiv.org/abs/1706.06571)) bounded the probability of each value of $a_2$ in a random petal diagram with $2n+1$ petals by $8n^{-1/10}$ and wrote that a bound $O(n^{-2})$ is desirable. In some other models of random knots much smaller bounds are known. For example, the unknot has exponentially small probability among closed self-avoiding walks of $n$ steps on the cubic lattice (Sumners and Whittington 1988, Pippenger 1989). For the Hamiltonian cycles of an embedded complete graph, a search of the web and arXiv up to 26 December 2026 found no earlier bound of the order $n^{-2}$ for a knot type or a value of $a_2$, and no earlier lower bound for the rank of the linking numbers of triangles. That does not prove that there is none.

## Reproduce locally

With Git and elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.1 and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The nine deliberate placeholders in Challenge produce warnings. Comparator checks the two modules against each other and allows only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone does not make that comparison.

The Zenodo archive holds the version of the project that the paper describes, with further Lean results and the check programs of the paper. Its theorems have other names.

## Origin and credit

Mohan Kolli directed the work. OpenAI Codex developed most of the arguments and most of the Lean files. Anthropic's Claude wrote the nine statements, connected them with the older files, and changed the code to the Lean module system. No human specialist has read the statements or the proofs. See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE) and [LICENSE](../../LICENSE).
