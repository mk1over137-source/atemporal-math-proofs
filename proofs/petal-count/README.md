# Counting cancellable petal permutations

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Paper](https://hexagonmath.org/2612.08439v1) · [Zenodo archive](https://doi.org/10.5281/zenodo.25658572) · Lean 4.37.1 · Apache 2.0

A petal diagram is a plane picture of a knot with a single crossing point. The knot passes this point $N=2n+1$ times, at $N$ different heights. Between two passages it runs around a loop, called a petal, and no petal lies inside another. The heights, numbered from the lowest to the highest and listed in the order of the passages, form a permutation. Both orders are read cyclically: the last entry is followed by the first, and the lowest and the highest entry are neighbours in height. Two entries that are neighbours in position and in height can be deleted without changing the knot. The remaining entries are then numbered again.

A permutation is **cancellable** if some sequence of deletions leaves one entry. Then the knot is trivial. The converse is false. Even-Zohar, in joint work with Hass, Linial and Nowik, asked in 2018 how many permutations are cancellable ([program of Permutation Patterns 2018](https://2018.permutationpatterns.com/docs/pp2018-program.pdf#page=78), pages 77 and 78, Question 7). Let $F_N$ be this number. [Slide 34 of the talk](https://2018.permutationpatterns.com/slides/Even-Zohar.pdf#page=34) places $F_{2n+1}$ between $8^nn!$ and $32^nn!$ up to polynomial factors.

## What is proved

[Challenge.lean](Challenge.lean) contains the definitions and eleven statements with Mathlib as the only import. [Solution.lean](Solution.lean) contains the proofs. [comparator.json](comparator.json) selects all eleven. No statement assumes an unproved fact.

| Name in `CancellablePetal` | What it says |
| --- | --- |
| `stretched_exponential` | $\log\bigl(F_{2n+1}/(27^nn!)\bigr)/n^{1/3}$ tends to $3(3/16)^{1/3}a\approx-4.0147$, where $a\approx-2.3381$ is the largest zero of the Airy function. |
| `explicit_bounds` | For every $n$ and $N=2n+1$: $N^{1-\beta}\,27^nn!\,e^{-20n^{1/3}}\le F_N\le 3e^6N^2\,27^nn!\,e^{-2n^{1/3}}$ with $\beta=6\log2/\log(3/2)$. |
| `growth`, `finite_bound` | $(F_{2n+1}/n!)^{1/n}\to27$, and $F_N\le N4^nn!\binom{3n}n\le N\,27^nn!$ for every $n$. |
| `recurrence` | For every odd $N\ge3$, an exact recurrence that determines $F_N$ from the values at smaller odd numbers. |
| `values` | $F_1,F_3,\ldots,F_{13}=1,\,6,\,110,\,3934,\,223470,\,17896406,\,1871944750$. |
| `airy_exists`, `airy_unique` | There is a pair as in `IsAiry`, and its zero lies between $-2.33811$ and $-2.3381$. The zero is the same for every such pair, and the function is unique up to a positive factor. |
| `star_circle`, `cancellable_unknot` | The star polygon of a permutation of at least three entries is an embedded circle in the three-sphere. If the permutation is also cancellable, an ambient isotopy takes the polygon onto a great circle. |
| `neighbours_iff` | The meaning of the definition `Neighbours`. |

By `cancellable_unknot`, for $N\ge3$ the star polygon of a uniformly random permutation of $N$ entries is unknotted with probability at least $F_N/N!$. This bound is weak for large $N$. It is about $0.30$ for $N=13$ and tends to zero faster than any exponential function.

## What is not proved

* Mathlib has no Airy function. `IsAiry A a` says that $A''=xA$, that $A(a)=0$, and that $A$ is positive and bounded to the right of $a$. The function $\mathrm{Ai}$ with its largest zero is such a pair. This is standard and not proved here.
* The star polygon joins the tips of the petals by horizontal chords at the heights of the permutation. That it is the knot of the petal diagram, or its mirror image if the diagram is traversed in the other direction, is standard and not proved here ([arXiv:1411.3308](https://arxiv.org/abs/1411.3308), Figure 4).
* Some permutations give the unknot and are not cancellable. An example is $1,9,3,5,7,10,2,4,8,11,6$ ([arXiv:1208.5742](https://arxiv.org/abs/1208.5742), Section 5). With nine petals there are $24992$ unknots up to rotation ([arXiv:2610.01596](https://arxiv.org/abs/2610.01596), Result B), and $F_9/9=24830$ of them are cancellable. Nothing here bounds the number of such permutations, so this project proves no upper bound for the probability of the unknot. It is known that this probability tends to zero ([arXiv:1706.06571](https://arxiv.org/abs/1706.06571), Theorem 5).
* The paper [The number of cancellable petal permutations](https://hexagonmath.org/2612.08439v1) by the same author proves more on paper: an error term $O(\log n)$ in the exponent, in place of the limit, and an asymptotic formula for a related count. Lean has neither. No specialist has read the paper.

## Definitions

* `Cancellable` keeps the names of the entries and their original ranks. After a deletion, two entries are neighbours if no pair of the remaining entries separates them in the cyclic order. By `neighbours_iff` this means that one of the two arcs between them is empty.
* `star w` is written out with coordinates. It has $2n+1$ equally spaced tips on a circle, one horizontal strand for each entry at the height of that entry, and vertical segments over the tips. The point $(h,x,y)$ of three-space is written as $(1,h,x,y)$ in $\mathbb R^4$ and then divided by its length. This maps three-space onto an open half of the three-sphere.
* `AmbientIsotopic X Y` asks for homeomorphisms $h_t$ of the whole three-sphere, $0\le t\le1$, such that $h_0$ is the identity and $h_1$ takes $X$ onto $Y$. Both $h_t(x)$ and $h_t^{-1}(x)$ must be continuous in $t$ and $x$ together. This is the usual notion.

[PetalDefinitions.lean](PetalDefinitions.lean) repeats these definitions word for word.

## Proof route

1. A cancellable permutation stays cancellable after every allowed deletion, so the order of the deletions does not matter ([PetalCyclic](PetalCyclic.lean)). An inclusion and exclusion over marked neighbours then gives the recurrence ([PetalMarks](PetalMarks.lean), [PetalPattern](PetalPattern.lean), [PetalBlocks](PetalBlocks.lean), [PetalSeries](PetalSeries.lean), [PetalRecurrence](PetalRecurrence.lean)). The seven values are computed from it ([PetalValues](PetalValues.lean)).
2. Cutting both cyclic orders at the last remaining entry reduces the count, up to a factor that is polynomial in $n$, to lists that are not read cyclically ([PetalLinear](PetalLinear.lean), [PetalCount](PetalCount.lean)). Counting the deleted pairs in stages gives `finite_bound` ([PetalStages](PetalStages.lean), [PetalUpper](PetalUpper.lean)). Inserting many neighbouring pairs at once gives a lower bound with the same rate 27 ([PetalRepair](PetalRepair.lean), [PetalInsert](PetalInsert.lean), [PetalLayout](PetalLayout.lean), [PetalGaps](PetalGaps.lean), [PetalRate](PetalRate.lean), [PetalGrowth](PetalGrowth.lean)).
3. The stages of step 2 give a sum over walks with the steps $-1$ and $+2$ ([StretchLowerWalk](StretchLowerWalk.lean)). This sum and $F_N$ agree up to a factor that is polynomial in $n$ (the files `StretchAlt*`).
4. Explicit functions that change by a controlled factor in every step of the walk give the explicit bounds ([StretchLower](StretchLower.lean), [StretchUpperTwo](StretchUpperTwo.lean), [StretchMain](StretchMain.lean)).
5. In the scaling limit the walk leads to Airy's equation on a half line. Small changes of its solution give upper and lower comparison functions, and with them the exact constant (the files `StretchAiry*`).
6. Ambient isotopies move the star polygon to a polygon whose corners lie alternately on two linked circles, one for the heights and one for the petals. Deleting an entry replaces three edges of this polygon by one. The edges move across two triangles that meet no other part of the polygon. In the end four edges remain, and they are moved to a great circle ([PetalProbability](PetalProbability.lean), [PetalGrid](PetalGrid.lean) and the files `Ambient*`).

## Relation to earlier work

The method of step 5 is that of Elvey Price, Fang and Wallner for compacted binary trees ([arXiv:1908.11181](https://arxiv.org/abs/1908.11181)). Ghosh Dastidar and Wallner ([arXiv:2404.08415](https://arxiv.org/abs/2404.08415)) extended it to a family of walks that contains, read backwards, a walk with the steps $-1$ and $+2$. A general theorem of Mallein on random walks ([arXiv:1307.4496](https://arxiv.org/abs/1307.4496)) suggests the value of the constant, but it does not apply directly. New here are the count of cancellable permutations, its recurrence and the reduction to the walk. A search of the web and arXiv from 24 to 26 December 2026 found no earlier answer to the question. That does not prove that there is none.

Two neighbouring strands whose heights differ by one can be deleted. This is a remark in Section 5 of Adams et al. ([arXiv:1208.5742](https://arxiv.org/abs/1208.5742)) and Corollary 5 of Colton, Glover, Hughes and Sandberg ([arXiv:1812.08930](https://arxiv.org/abs/1812.08930)). The lowest and the highest strand can also be deleted if they are neighbours, because the top strand can be moved to the bottom ([arXiv:1311.0526](https://arxiv.org/abs/1311.0526), after Definition 2).

## Reproduce locally

With Git and elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.1 and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The eleven deliberate placeholders in Challenge produce warnings. Comparator checks the two modules against each other and allows only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone does not make that comparison.

The Zenodo archive holds the version of the project that the paper describes, with the check programs of the paper. Its theorems have other names. Appendix A of the paper quotes them.

## Origin and credit

Mohan Kolli directed the work. OpenAI Codex developed the proofs of the recurrence, the values, the lower bound for the growth rate and the isotopies. AI reviews by Anthropic's Claude supplied the value 27 and the idea behind `finite_bound`, and Codex wrote the Lean proof. Claude developed the proofs of the explicit bounds and of the exact constant, and wrote this version for the Lean module system. No human specialist has read the statements or the proofs. See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE) and [LICENSE](../../LICENSE).
