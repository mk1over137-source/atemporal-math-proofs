# Linking number, signature and writhe of random two-component two-bridge links

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Hexagon 2612.08000v1](https://hexagonmath.org/2612.08000v1) · Lean 4.37.1 · Apache 2.0

Pick a two-bridge link with two components and $c$ crossings at random, and give its components a random relative orientation. How are its linking number $\lambda$ and its signature $\sigma$ distributed when $c$ is large, and how do they depend on each other?

## The result

Let $\xi=\sigma+\lambda$, which is the average of the signatures for the two relative orientations, and let $M$ be the sum of the signs of the self-crossings in a reduced alternating diagram. As $c\to\infty$, uniformly over all integers with $m\equiv c$ and $l\equiv x+1$ modulo $2$,

$$
\Pr(M=m,\ \xi=x,\ \lambda=l)=\frac{6\sqrt3}{(2\pi c)^{3/2}}\exp\left(-\frac{6x^2+3l^2+3(m+x)^2}{4c}\right)+o(c^{-3/2}).
$$

No other values occur. Hence $\xi$, $\lambda$ and $M+\xi$, divided by $\sqrt c$, converge jointly to independent normal variables with variances $1/3$, $2/3$ and $2/3$. Asymptotically, one third of the variance of the signature is there without orientations, and two thirds come from the linking number.

A link and its mirror image count separately unless they are isotopic.

## Relation to earlier work

For two-bridge knots, which have one component, much is known. [Stoimenow](https://arxiv.org/abs/math/0210174) counted them by genus and signature, and [Baker, Cohen, Dam, Felber, Madras, Saha and Thackrah](https://arxiv.org/abs/2604.21107) proved a central limit theorem for the signature. Links with two components have a second source of randomness, the relative orientation, and a second classical invariant, the linking number. [Ray and Diao](https://arxiv.org/abs/2204.12538) counted oriented rational links by genus. [Dion and Ray](https://arxiv.org/abs/2203.11422) ordered the links by a height and found how often the linking number is not divisible by a given odd prime. [Diao and Hetyei](https://arxiv.org/abs/2603.21049) used finite automata for the crossing signs and the number of components. [Diao, Finney and Ray](https://arxiv.org/abs/2007.02819) counted oriented rational links by their deficiency. [Kim, No and Yoo](https://arxiv.org/abs/2403.11512) gave a simple proof of Tuler's formula for the linking number. We found no limit law in these papers. The theorem above says how the two invariants vary together. A search of the web and arXiv from 21 to 25 December 2026 found no earlier joint local limit theorem for them. That does not prove that there is none.

## How a link is modelled

Links in space are not defined here. A link is given by a word in Conway's two twists $R$ and $L$. The definitions follow the four strand ends of the growing diagram, with their orientations, and read off every crossing with its sign and with the information whether it joins a component to itself.

| Notion | Definition in [Challenge.lean](Challenge.lean) |
| --- | --- |
| The link $S(p,q)$ of a word | `twoBridge`, through Conway's fraction |
| Isotopic unoriented links | `Schubert`, the condition $p=p'$ and $q'\equiv q^{\pm1}$ modulo $p$ |
| A link with $c$ crossings | An element of `links c`, the set of all words of length $c-2$ that satisfy this condition with a given word |
| $M$ and $\lambda$ | `selfSum`, the sum of the signs of the self-crossings, and `linking`, half the sum of the signs of the other crossings |
| $\sigma$ and $\xi$ | `signature`, Traczyk's formula, and `average` |
| Uniform link and orientation | `mean`, `prob` and `variance` |

These facts connect the model with links in space. They are not proved here. They are cited from the literature, except where the paper is named.

- The closure of a word is the two-bridge link $S(p,q)$ ([Conway; Kauffman and Lambropoulou](https://arxiv.org/abs/math/0212011)). The rules for ends, signs and smoothings were read from the drawing by hand.
- Schubert's theorem says that the condition above decides isotopy of unoriented links.
- The diagrams are reduced and alternating. This is proved in Section 2 of the paper. By the theorem of Kauffman, Murasugi and Thistlethwaite they then have the least number of crossings.
- Traczyk's formula gives the signature of such a diagram. Here it is the definition of `signature`, in place of the signature of a Seifert matrix. The value is normalized to $-2$ for the right-handed trefoil.
- By the flype theorem of Menasco and Thistlethwaite, $M$ does not depend on the reduced alternating diagram.

One theorem ties the model to classical formulas that use no diagram. By `classical_sums`, for every word with two components `signature` and `linking` are the sums that Shinohara and Tuler found for $S(p,q)$. These sums use only $p$ and $q$.

[WritheChecks.lean](WritheChecks.lean) evaluates the definitions on the trefoil, the Hopf link and the examples of the paper.

## Twenty-one statements to compare

[Challenge.lean](Challenge.lean) contains the definitions and statements with Mathlib as the only import. [Solution.lean](Solution.lean) contains the proofs. The names are in the namespace `TwoBridge`, and [comparator.json](comparator.json) selects all of them.

| Paper | Name | What it says |
| --- | --- | --- |
| Proposition 4 | `word_of_link` | Every pair $(p,q)$ of coprime integers with $0<q<p$ comes from exactly one word. |
| Not stated in the paper, a classical criterion | `two_components_iff` | The closure has two components exactly when $p$ is even. |
| Proposition 4 | `same_link_iff` | Two words give the same link exactly when they are equal or reversed. |
| Section 2 | `same_invariants` | Words of the same link have the same $\xi$, and the same $M$ and $\lambda$ once their relative orientations are matched. |
| Section 1 | `halves_exact` | The divisions by two in $\lambda$ and $\xi$ are exact, and reversing one component negates $\lambda$. |
| Section 1 | `signature_eq` | $\sigma=\xi-\lambda$. |
| Section 7, checked there by computer up to length 12 | `classical_sums` | The signature and the linking number are the sums of Shinohara and Tuler. |
| Lemma 3, except that the diagram is reduced | `state_circles` | A word of length $n$ gives $n+2$ crossings, and the two extreme smoothings give $W=2+\#R$ and $B=2+\#L$ circles. |
| Lemma 5 | `average_letters` | $2\xi=-(M+D)$, where $D$ counts the letters $R$ minus the letters $L$. |
| Section 1 | `mass_one` | For $c\ge4$ there are links with $c$ crossings, and the probabilities add up to one. |
| Theorem 1 | `joint_local_limit`, `joint_support` | The local limit theorem above, and that no other values occur. |
| Theorem 1 | `joint_convergence` | Convergence in law, tested with bounded continuous functions. |
| Corollary 2 | `signature_local_limit`, `linking_local_limit`, `average_local_limit` | The local limits for $\sigma$, $\lambda$ and $\xi$. |
| Proposition 8 | `variances` | The four variances, with an explicit error that decays exponentially. |
| Equation (7), average over orientations | `predicted_average` | The writhe predicted by Cerf and Stasiak, averaged over orientations, is $(4M-6\xi)/7$. |
| Theorem 10 | `predicted_variance`, `predicted_local_limit`, `predicted_zero` | The variance $44c-144$ of $4M-6\xi$ up to an exponentially small error, its local limit theorem, and the probability $\sim1/\sqrt{22\pi c}$ that it vanishes. |

## Proof route

A letter permutes six states, which record the marked end and the relative orientation, and multiplies by a number of modulus one. [WritheWalk](WritheWalk.lean) measures how much six steps contract, [WritheLimit](WritheLimit.lean) finds the limit of the characteristic function, and [WritheLocalLimit](WritheLocalLimit.lean) inverts the Fourier transform. [WritheLinks](WritheLinks.lean) passes from words to links. The paper uses the poles of a generating function instead.

## Reproduce locally

With Git and elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.1 and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The twenty-one deliberate placeholders in Challenge produce warnings. Comparator checks the two modules against each other and allows only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone does not make that comparison.

## Origin and credit

This is a port of the [Lean 4.33.1 archive](https://doi.org/10.5281/zenodo.25642616) with all its 17 modules. [WritheModel](WritheModel.lean), [WritheStatement](WritheStatement.lean) and [WritheSums](WritheSums.lean) are new. The first defines the means over links without quotient types. The second proves that they agree with the means of the archive and that the total mass is one. The third proves the classical sums. An earlier Lean file by the same author, [Left to Solve #327288](https://github.com/lefttosolve2/open-math-agents/pull/327288), models the same diagrams in another way and proves the identity for the predicted writhe of one word. It has no limit theorem, and none of its code is used here. The question about the predicted writhe is [Reddmann's](https://mathoverflow.net/questions/509245/a-variant-to-the-cerf-stasiak-formula-thurston-variant).

Mohan Kolli directed the work. OpenAI Codex wrote a first version of the paper. Anthropic's Claude derived the results on links, wrote the paper in its present form, the Lean proofs and this port. No human specialist has read the statements or the proofs. See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE) and [LICENSE](../../LICENSE).
