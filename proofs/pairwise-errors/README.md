# The sharp constant for reducing quantum state discrimination to pairs

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Atemporal Research](https://atemporalresearch.org) · [Paper](https://hexagonmath.org/2612.08558v1) · [Zenodo archive](https://doi.org/10.5281/zenodo.25661201) · Lean 4.37.1 · Apache 2.0

A quantum system is in one of $N$ known states. The state $i$ has density matrix $\varrho_i$ and occurs with probability $w_i$. One measurement with $N$ outcomes guesses the state. Let $E$ be its least probability of error. A test between two of the states, $i$ and $j$, has effects $M$ and $1-M$ with $0\le M\le1$. Its error is $w_i\operatorname{tr}\varrho_i(1-M)+w_j\operatorname{tr}\varrho_jM$, the probability that the state is $i$ or $j$ and the test names the other one. Let $p$ be the sum of the least errors over all pairs $i<j$. How large can $E$ be for a given $p$?

Audenaert and Mosonyi conjectured in 2014 that $E\le c\,p$ with a constant that depends only on $N$ ([arXiv:1401.7658](https://arxiv.org/abs/1401.7658), Conjecture 2.3). Cheng and Liu proved this with the constant 8 ([arXiv:2606.06246](https://arxiv.org/abs/2606.06246)). Lee and Lami proved it with the constant 4, which is best possible for all $N$ together, and asked for the best constant for each fixed $N$ ([arXiv:2609.28440](https://arxiv.org/abs/2609.28440), page 3). This project proves that the best constant is

$$C_N=\bigl(1+\sqrt{1-2/N}\,\bigr)^2\qquad\text{for every }N\ge2.$$

## What is proved

[Challenge.lean](Challenge.lean) contains the definitions and eleven statements with Mathlib as the only import. [Solution.lean](Solution.lean) contains the proofs. [comparator.json](comparator.json) selects all eleven. No statement assumes an unproved fact.

| Name in `PairErrors` | What it says |
| --- | --- |
| `best_constant` | For every $N\ge2$ the least $C$ with $E\le C\,p$, for all families of $N$ positive semidefinite complex matrices of every size, is $C_N$. |
| `universal_bound` | The inequality for real and complex matrices, any finite index type and any total trace. |
| `simplex_attains` | For every $N\ge2$ there are $N$ equally likely states in dimension $N-1$ with $E=\frac1N=C_Np$. |
| `error_bounds` | For $N\ge3$ and total trace one, $E\ge\frac{2p}N$, and $E$ is at most the minimum of $C_Np$, $1-\frac{1-r}{2r}\bigl(C_N-\frac{1+C_Np}{N-1}\bigr)$ and $1-\frac2N+\frac{2p}{N(N-1)}$ with $r=\sqrt{1-2/N}$. |
| `smallest_error` | For $N\ge1$ the sum $p$ takes exactly the values in $[0,\frac{N-1}2]$, and the least $E$ for given $p$ is $2p/N$. |
| `largest_error` | For $N\ge3$ the largest $E$ for given $p$ is the upper bound in `error_bounds` if $p\le\frac{N-1-\sqrt{N(N-2)}}2$ or $p\ge\frac{N-1-\sqrt{N/(N-2)}}2$. |
| `three_states` | For three states the possible pairs $(p,E)$ form the quadrilateral with the vertices $(0,0)$, $(1-\frac{\sqrt3}2,\frac13)$, $(\frac12,\frac12)$, $(1,\frac23)$. |
| `best_constant_tests` | $C_N$ is also the least $C$ such that for all tests $F_{ij}\ge0$, $F_{ij}+F_{ji}=1$, there is one measurement with $M_i\ge1-C\sum_{j\ne i}F_{ij}$ for all $i$. |
| `pretty_good_bound` | For $N\ge2$ and total trace one, the error of the pretty good measurement is at least $E$, and at most $\frac u{1+u}$ with $u=4p(1-\frac p{N-1})$, and at most $4p$. |
| `pairError_formula`, `optError_attained` | The two least errors are attained, and the error for a pair is $\frac12(\operatorname{tr}A+\operatorname{tr}B-\lVert A-B\rVert_1)$. |

## What is not proved

* For $N\ge4$ and $p$ strictly between the two ranges in `largest_error` the largest $E$ is not known in general. The upper bound in `error_bounds` is not attained there, because the smaller one of the bounds in Theorem 5 and Proposition 6 of the paper is strictly less. The eleven statements do not contain this.
* The paper [The sharp constant for reducing quantum state discrimination to pairs](https://hexagonmath.org/2612.08558v1) by the same author proves more: when equality holds in the bound for the pretty good measurement, that the constant $C_N$ is too small for the pretty good measurement if $N\ge3$, that the supremum of $E$ over all $N$ for given $p$ is $\frac{4p}{1+4p}$, that the quadrilateral in `three_states` is the same for three equally likely states, and the bound in `pretty_good_bound` also for the square measurement. The eleven statements contain none of this. No specialist has read the paper.
* All matrices are finite. States on infinite dimensional spaces are not treated.

## Definitions

* The weighted states are positive semidefinite matrices `A i`, the density matrices multiplied by their probabilities. `universal_bound` and `best_constant` need no condition on the traces, since both sides are homogeneous. In `errorRegion` the traces add up to one.
* `pairError A B` is the infimum of $\operatorname{tr}A(1-M)+\operatorname{tr}BM$ over $0\le M\le1$, and `optError A` the infimum of $\sum_i\operatorname{tr}A_i(1-E_i)$ over all measurements $E$. `rtr` is the real part (`RCLike.re`) of the trace. The traces of these products are real. The last row of the table says that both infima are attained.
* `prettyGood A i` is $S^{-1/2}A_iS^{-1/2}$ with $S=\sum_iA_i$. If $S$ is singular the inverse is taken on its support. Then the operators sum to the projection on the support. No state has weight outside of it, so the error is the same for every way to complete them to a measurement.
* The order on the index type is used only to list every pair once.

[PairDefinitions.lean](PairDefinitions.lean) repeats these definitions word for word.

## Proof route

1. An optimal measurement and the dual matrix of Holevo and of Yuen, Kennedy and Lax give a positive semidefinite block matrix $X$ with unit diagonal blocks, such that both sides of the inequality are linear in the same unknown matrices ([PairDuality](PairDuality.lean), [PairStates](PairStates.lean), [PairLinear](PairLinear.lean)). A lower bound for each pair error comes from one test ([PairHalf](PairHalf.lean)).
2. So it is enough to find a matrix $J$ for every such $X$ with two families of positive blocks. For $N\ge5$ the choice is $J=f(X)-2\gamma(k\vartheta+\vartheta k)$ with $k=(1-X)_+^2$ and a block diagonal matrix $\vartheta$ made from the diagonal blocks of $k$ ([PairBlock](PairBlock.lean), [PairLocal](PairLocal.lean), [PairSpectral](PairSpectral.lean)).
3. Two inequalities for the diagonal blocks reduce the claim to two quadratic forms in three and four real variables whose coefficients depend on $N$ and on one eigenvalue of $X$. They are nonnegative because certain polynomials have nonnegative coefficients in a suitable basis ([PairForms](PairForms.lean), [PairFormG](PairFormG.lean), [PairFormT](PairFormT.lean)).
4. For $N=3$ and $N=4$ these two forms are not both nonnegative. There the proof uses exact sums of squares of polynomials in noncommuting reflections. This generalizes Newton's proof for three states ([Zenodo 25167158](https://doi.org/10.5281/zenodo.25167158)). The kernel evaluates the certificates ([PairMajorant](PairMajorant.lean), [PairWords](PairWords.lean), [PairCertificate](PairCertificate.lean), [PairThree](PairThree.lean), [PairFour](PairFour.lean)).
5. The regular simplex gives equality ([PairFrame](PairFrame.lean), [PairBest](PairBest.lean)). The bound for the complements of the states gives the second range in `largest_error` ([PairDual](PairDual.lean), [PairRegionAll](PairRegionAll.lean)).
6. The statement about tests follows from the one about states by separating a point from a closed convex set ([PairTournament](PairTournament.lean)).
7. The bound for the pretty good measurement has its own proof with a weighted Cauchy–Schwarz inequality ([PairSums](PairSums.lean), [PairLyapunov](PairLyapunov.lean), [PairPretty](PairPretty.lean), [PairSupport](PairSupport.lean)).

## Relation to earlier work

Lee and Lami give the regular simplex as a lower bound and prove the constant 4. Their theorem also has a separate Lean proof on Prove2Me, for a statement written by Iris Ye ([Prove2Me](https://prove2.me/theorems/3459eaf4-295f-58ca-a77b-f06b50f6a138)). The bound for the pretty good measurement extends their argument. For equally likely pure states Xie had the constant $C_N$ ([Zenodo 23441704](https://doi.org/10.5281/zenodo.23441704)).

For three equally likely states Weiner proved $E\le C_3p$ if $E\ge\frac13$, and conjectured $E\le p+\frac{\sqrt3}2-\frac23$ ([arXiv:2609.17920](https://arxiv.org/abs/2609.17920)). Wang proved the conjecture ([Zenodo 23658848](https://doi.org/10.5281/zenodo.23658848)) and Newton a stronger form ([Zenodo 25167158](https://doi.org/10.5281/zenodo.25167158)). Chen ([Zenodo 24587266](https://doi.org/10.5281/zenodo.24587266)) and Fan ([Zenodo 24655465](https://doi.org/10.5281/zenodo.24655465)) proved it for all probabilities. This gives $E\le C_3p$ for all families of three states with $E\ge\frac13$. Chaturvedi, Pawłowski and Saha found the constant $C_3$ numerically for three equally likely states ([arXiv:2110.13124](https://arxiv.org/abs/2110.13124)). Wang reduced their inequality to $E\le C_3p$ and left that open.

The lower bound $2p/N$ and the bound for a random pair, the last one in `error_bounds`, are due to Loubenets ([arXiv:2105.06076](https://arxiv.org/abs/2105.06076)). The first one also follows from a bound of Qiu and Li ([arXiv:0812.2378](https://arxiv.org/abs/0812.2378)). The paper has a full list. Searches of the web, arXiv and Zenodo on 25 and 26 December 2026 found no other proof of the constant for general states. That does not prove that there is none.

## Reproduce locally

With Git and elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.1 and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The eleven deliberate placeholders in Challenge produce warnings. Comparator checks the two modules against each other and allows only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone does not make that comparison.

The Zenodo archive holds the version of the project that the paper describes, with the check programs of the paper. Its theorems have other names.

## Origin and credit

Mohan Kolli directed the work. Anthropic's Claude chose the question, developed the proofs and wrote the Lean files. No human specialist has read the statements or the proofs. See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE) and [LICENSE](../../LICENSE).
