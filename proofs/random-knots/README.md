# A limit law for random petal diagrams from three properties of finite type invariants

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Hexagon 2612.08006v1](https://hexagonmath.org/2612.08006v1) · Lean 4.37.1 · Apache 2.0

Every knot has a petal diagram, a plane curve with $2n+1$ straight strands through one point, joined by $2n+1$ petals. The heights of the strands at that point form a permutation. A uniformly random permutation gives a random knot $K_{2n+1}$. [Even-Zohar, Hass, Linial and Nowik](https://arxiv.org/abs/1411.3308) conjectured (Conjecture 5) that for a finite type invariant $v$ of order $m$ the numbers $v(K_{2n+1})/n^m$ converge in law.

## What is proved, and from what

**Theorem.** Let $V$ be a family of real functions of the crossing choices that satisfies the three properties below. Then there is a probability measure $\mu$ on $\mathbb R$ such that the law of $V/n^m$ on uniformly random petal diagrams converges weakly to $\mu$. The measure has all moments, and all moments converge.

The theorem does not identify $\mu$, which can be a point mass, for example if the order of the invariant is less than $m$.

**Casson invariant.** For one invariant the three properties are proved as well. Let `casson` be the formula of Polyak and Viro for the Casson invariant $c_2$, written out for star diagrams. It has the three properties with $m=2$. So the law of `casson` divided by $n^2$ on random petal diagrams converges, with all moments, and this statement has no hypothesis. The mean of `casson` is $n(n-1)/24$, and the limit has mean $1/24$. That `casson` is the invariant $c_2$ of the knot is the theorem of Polyak and Viro, which is cited and not proved here. Below, $c_2$ stands for `casson`.

The three properties are the fields of the structure `FiniteTypeFacts m V` in [Challenge.lean](Challenge.lean). In the general theorem they are **hypotheses**. The structure is not the definition of a finite type invariant. Knots, isotopy and finite type invariants are not defined in this project. For an invariant of finite type and order at most $m$ the three properties are known:

| Field | Meaning | Source |
| --- | --- | --- |
| `alternating` | The alternating sum over the changes of $m+1$ crossings of a star diagram is zero. | The condition that defines order at most $m$, here only for star diagrams. An alternating sum over a bit of two strands that do not cross vanishes since its terms cancel. |
| `rotate` | The top strand of a petal diagram can be moved to the bottom. | [Adams et al.](https://arxiv.org/abs/1311.0526), after Definition 2 |
| `remove` | Two consecutive strands with neighbouring heights can be removed. | [Colton, Glover, Hughes and Sandberg](https://arxiv.org/abs/1812.08930), Corollary 5 |

Here the star diagram with $2n+1$ strands is the closed polygon with straight strands that joins the tips of the petals. Two strands cross once unless they are cyclic neighbours. `Choice` has one bit for each pair of strands, which says whether the earlier strand is the upper one. `V n c` stands for the value of the invariant on the star diagram with $2n+1$ strands and the crossing choice `c`, and `petal π` is the choice given by the heights of a permutation.

The formula of Polyak and Viro is in Internat. Math. Res. Notices 1994, no. 11, 445–453. It is a sum over pairs of crossings. Even-Zohar, Hass, Linial and Nowik wrote it out for star diagrams before ([arXiv:1411.3308](https://arxiv.org/abs/1411.3308), Section 2). Their Lemma 8 is the formula, and their Proposition 10 is the order of the crossings on a strand, which `group` and `MeetsBefore` describe. Three things check the definition. The value is $1$ for a diagram of the trefoil. The mean $n(n-1)/24$ is the one that Even-Zohar, Hass, Linial and Nowik found. And the program [checks/casson.py](checks/casson.py) compares `casson` with the second Conway coefficient on 1,820 star diagrams with 5 to 13 strands, among them all petal diagrams with 5 petals. It takes the crossings from the coordinates of the star polygon and the coefficient from the Alexander matrix.

Two of the three hypotheses cannot be dropped (this remark is not formalized). The square of the Casson invariant satisfies `rotate` and `remove` but has order four, and divided by $n^2$ it does not converge. The values $V_n=(-1)^n$ satisfy `alternating` with $m=0$ and `rotate`, but not `remove`, and they do not converge. Whether `rotate` can be dropped was not examined.

## Relation to earlier work

Even-Zohar, Hass, Linial and Nowik proved that all moments of the Casson invariant and of the invariant $v_3$ in the petal model are polynomials in $n$, with the degrees that the conjecture suggests (their Theorems 2 and 3). They found the first limiting moments of $c_2/n^2$, among them $1/24$ and $7/960$, so its limit is not a point mass (this conclusion is not formalized). New here are the convergence in law and the general theorem, which gives both conclusions for every family with the three properties. A search of the web and arXiv from 22 to 25 December 2026 found no earlier proof of the conjecture. That does not prove that there is none.

## Six statements to compare

[Challenge.lean](Challenge.lean) contains the definitions and statements with Mathlib as the only import. [Solution.lean](Solution.lean) contains the proofs. [comparator.json](comparator.json) selects all six.

| Paper | Name | What it says |
| --- | --- | --- |
| Theorem 1(a) for petal diagrams and one invariant, from the three hypotheses | `RandomPetal.petal_limit_law` | The theorem above. |
| Proposition 8 without the formula for the coefficients, from the three hypotheses | `RandomPetal.petal_moment_polynomial` | The mean of $V^k$ over all petal diagrams with $2n+1$ petals is a polynomial in $n$ of degree at most $km$. |
| Not in the paper | `RandomPetal.casson_facts` | The Casson invariant has the three properties with $m=2$. |
| Theorem 1(a) for the Casson invariant | `RandomPetal.casson_limit_law` | The law of $c_2/n^2$ converges, with all moments, to a limit of mean $1/24$. |
| Not in the paper, due to Even-Zohar, Hass, Linial and Nowik | `RandomPetal.mean_casson` | The mean of $c_2$ is $n(n-1)/24$. |
| A check of the definition | `RandomPetal.casson_trefoil` | The Casson invariant of a trefoil diagram is $1$. |

The paper also gives a formula for the limit, its density, joint convergence, and similar results for grid diagrams, random polygons, links and braids. None of these is formalized.

## Proof route

1. By `rotate` the strand $0$ may be taken to be the lowest one, and the other heights may be taken independent and uniform ([PetalPermutation](PetalPermutation.lean)). Pair the strands $2k+1$ and $2k+2$ to a loop. The value of $V$ is a sum of terms $\Phi(S)$ over sets $S$ of loops ([PetalMobius](PetalMobius.lean), [PetalKernel](PetalKernel.lean)).
2. Exchange the two strands of a loop at random. The terms then vanish for more than $2m$ loops, where the exchanged ones count twice ([PetalSwap](PetalSwap.lean)). So $\Phi(S)$ and $\Phi(S')$ are orthogonal unless $S\cup S'$ is small, and the second moment is at most a constant times $(n+1)^{2m}$ ([PetalSquare](PetalSquare.lean)).
3. Round the heights, cut the loops into blocks and drop sets with two loops in one block. The error is small in mean square ([PetalRound](PetalRound.lean), [PetalBlock](PetalBlock.lean)).
4. What is left is a polynomial in normalized counts ([PetalCount](PetalCount.lean), [PetalCentre](PetalCentre.lean)), and the central limit theorem for random vectors applies ([PetalClt](PetalClt.lean), [PetalSpread](PetalSpread.lean), [PetalLimit](PetalLimit.lean)).
5. Powers of $V$ satisfy the same hypotheses, so all moments converge ([PetalMoments](PetalMoments.lean), [PetalTheorem](PetalTheorem.lean)).
6. The mean over all permutations is a sum over the number of loops, which gives the polynomial ([PetalMean](PetalMean.lean)).
7. For the Casson invariant, moving the first strand to the end does not change the sum over pairs of crossings. This reduces `rotate` and `remove` to strands at the start, where the terms cancel ([PetalCassonModel](PetalCassonModel.lean), [PetalCassonShift](PetalCassonShift.lean), [PetalCasson](PetalCasson.lean)). The property `alternating` holds since each term depends on two bits. By step 6 the mean is a polynomial of degree at most $2$. The kernel finds its values for $n=0,1,2$ by going through all permutations, and they determine it. The mean $1/24$ of the limit follows from the convergence of the first moment. The value for the trefoil is also computed by the kernel.

The paper uses a limit theorem for stochastic integrals in place of steps 3 and 4.

## Reproduce locally

With Git and elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.1 and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The six deliberate placeholders in Challenge produce warnings. Comparator checks the two modules against each other and allows only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone does not make that comparison.

## Origin and credit

This is a port of the [Lean 4.33.1 archive](https://doi.org/10.5281/zenodo.25642618) with all its 16 modules. The modules on the Casson invariant are new. The paper is a preprint without peer review. Mohan Kolli directed the work. Anthropic's Claude developed the proof and wrote the Lean files and this port. No human specialist has read the statements or the proofs. See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE) and [LICENSE](../../LICENSE).
