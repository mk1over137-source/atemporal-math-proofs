# Sharp Lieb–Oxford and free-energy bounds for the one-dimensional log gas

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Atemporal Research](https://atemporalresearch.org) · [Paper](https://hexagonmath.org/2612.09804v1) · [Supplement](https://hexagonmath.org/2612.09489v1) · [Zenodo archive](https://doi.org/10.5281/zenodo.25693577) · Lean 4.37.1 · Apache 2.0

$N$ particles on the line, or on the unit circle with the chord distance $d$, repel each other with the energy

$$H(x)=\sum_{i<j}-\log d(x_i,x_j).$$

Suppose only the density $\rho$ is known, the sum of the $N$ marginals, with $\int\rho=N$. How low can the mean energy be? And how low can the free energy $\beta\,\mathbb E H+\mathrm{Ent}(P)$ be at the inverse temperature $\beta$? Put

$$\mathrm{Ent}(f)=\int f\log f,\qquad D(\rho)=-\iint\rho(x)\rho(y)\log d(x,y)\,dx\,dy.$$

This project proves, for every $N\ge1$ and without a symmetry assumption,

$$\mathbb E_PH\ \ge\ \tfrac12D(\rho)-\tfrac12\mathrm{Ent}(\rho)-\tfrac N2\log2\pi$$

for all laws $P$ with density $\rho$, and for all joint densities $P$ and all $\beta>0$

$$\beta\,\mathbb E_PH+\mathrm{Ent}(P)\ \ge\ \tfrac\beta2D(\rho)+\bigl(1-\tfrac\beta2\bigr)\mathrm{Ent}(\rho)-c_N(\beta),$$

with the best constants. With $\gamma=\beta/2$,

$$c_N(\beta)=\gamma N\log2\pi+\begin{cases}\log\dfrac{\Gamma(1+\gamma N)}{\Gamma(1+\gamma)^N}+(1-\gamma)N\log N,&\beta\le2,\\[2mm]\log N!,&\beta>2.\end{cases}$$

## What is proved

[Challenge.lean](Challenge.lean) contains the definitions and seventeen statements with Mathlib as the only import. [Solution.lean](Solution.lean) contains the proofs. [comparator.json](comparator.json) selects all seventeen. No statement assumes an unproved fact.

| Names in `LogGas1D` | What they say |
| --- | --- |
| `line_finite`, `circle_finite` | For admissible $\rho$ the integrals $\mathrm{Ent}(\rho)$ and $D(\rho)$ converge absolutely. |
| `line_energy_bound`, `circle_energy_bound` | The bound for the energy, for every law with density $\rho$ (Theorem 1 (a) of the paper). |
| `line_energy_attained`, `circle_energy_attained` | For every $N$ there is equality for some law with the density $N/(\pi(1+x^2))$ on the line, or with constant density on the circle. |
| `line_free_energy_bound`, `circle_free_energy_bound` | The bound for the free energy, for every $\beta>0$ (Theorems 2 and 3). The free energy may be $+\infty$. |
| `line_cost_least`, `circle_cost_least` | $c_N(\beta)$ is the least constant for every $N\ge1$ and $\beta>0$. |
| `line_equality_iff`, `circle_equality_iff` | Equality never holds if $\beta>2$ and $N\ge2$. Otherwise it holds exactly if $\rho$ is a sum of $N$ Cauchy densities on the line, or of $N$ Poisson kernels on the circle, all equal if $\beta<2$, and $P$ is the Gibbs density determined by $\rho$. |
| `line_equality_attained`, `circle_equality_attained` | All these densities $\rho$ occur. |
| `circle_stability` | For $0<\beta<2$, $\int z\rho(z)=0$ and joint densities with finite entropy and energy, a small deficit $F$ controls the relative entropy $K$ with respect to the circular $\beta$-ensemble, $cK\le F\le K$, with some $c>0$ that depends only on $N$ and $\beta$ (part of Theorem S8 of the supplement). |
| `line_discriminant`, `circle_discriminant` | The two inequalities of Theorem 7. |

## What is not proved

* Equality in Theorem 1. The paper proves that it holds exactly for random level sets of finite Blaschke products. Here there is one example for each $N$.
* The exact formula for the difference of the two sides in Theorem 1, the equality cases of Theorem 7, and the results of Section 8 of the paper on stability at zero temperature and for $\beta\ge2$.
* The other applications in the paper (partition functions, exchange energies, random matrices, ground states on the circle), and all results of the supplement except Theorem S8.
* For $0<\beta<2$ the paper describes the equality cases as images of the circular $\beta$-ensemble under conformal maps. Here they are given by the formula for the Gibbs density.
* Theorem S8 also says that some Möbius map of the circle gives $\int z\rho(z)=0$. The statement `circle_stability` is about densities that have this property. The library proves that such a map exists and gives the estimate for it, in `Thermal.Stability.circle_stability` and `line_stability`. That a common rotation changes nothing is not stated in Lean. The constant $c$ is not explicit. Theorem S9 on the critical threshold is proved only on paper.
* No specialist has read the paper.

## Definitions

* An admissible density is measurable and nonnegative, has mass $N$ and a finite integral $\int\rho\log^+\rho$. On the line $\int\rho\log(1+|x|)$ is finite too.
* `arc` is arc length on the unit circle, of mass $2\pi$. Points of the circle are complex numbers of modulus one. The paper uses angles.
* In Lean $\log0=0$. In the statements for general laws the points are assumed to be distinct almost surely and $H$ to be integrable, since otherwise the mean energy is $+\infty$. For joint densities coinciding points form a null set.
* `extendedIntegral` has values in $[-\infty,\infty]$. It is the integral of the positive part minus that of the negative part, with $\infty-\infty=-\infty$. So the lower bounds also say that the negative parts have finite integrals.
* `gibbs ν γ ρ` is the probability density proportional to $\prod_{i<j}d(x_i,x_j)^{2\gamma}\prod_ie^{2\gamma U(x_i)}(\rho(x_i)/N)^{1-\gamma}$ with the potential $U$ of $\rho$. The equality statements use $\gamma=\min(\beta/2,1)$.
* `circularEnsemble` contains the normalising constant of the circular $\beta$-ensemble. The library proves that its integral is one (`Thermal.Sharp.P_mass`).

[GasDefinitions.lean](GasDefinitions.lean) repeats these definitions word for word.

## Proof route

1. The bound for the energy is proved first for angles on the circle, from a representation of the energy by the quantile function of $\rho$ and a shift of its phase ([Comonotone](LogGas/Comonotone.lean), [PhaseShift](LogGas/PhaseShift.lean), [Average](LogGas/Average.lean), [Law](LogGas/Law.lean), [Circle](LogGas/Circle.lean)). The map $x\mapsto2\arctan x$ gives the line ([Line](LogGas/Line.lean)).
2. For $\beta\le2$ relative entropy reduces the bound for the free energy to a bound for one integral over configurations. It is followed while $\rho$ is smoothed by the Poisson kernel ([PoissonEvolution](Thermal/PoissonEvolution.lean)). An identity writes the analytic degree as a sum of squares with the coefficients $\gamma$ and $1-\gamma$ ([Shift](Thermal/Shift.lean)). Testing it with suitable functions shows that the derivative has a sign ([AngularEstimate](Thermal/AngularEstimate.lean), [AllTemperatures](Thermal/AllTemperatures.lean)). The value for constant $\rho$ is Dyson's integral, first for integer exponents by Good's argument ([DysonGood](Thermal/DysonGood.lean), [DysonReal](Thermal/DysonReal.lean)).
3. For $\beta>2$ the bound at two is combined with the bound for the energy ([Above](Thermal/Above.lean)). The constant is optimal because of densities with $N$ separated parts ([PacketOptimal](Thermal/PacketOptimal.lean)).
4. For $\beta\le2$ the squares vanish only for the densities in the equality statements ([EqualAll](Thermal/EqualAll.lean)), and all of these occur ([EqualRealize](Thermal/EqualRealize.lean)). For $\beta>2$ and $N\ge2$ a variation of $P$ rules out equality ([EqualHighClip](Thermal/EqualHighClip.lean)). Stability follows by compactness ([StabCoercive](Thermal/StabCoercive.lean), [StabFrame](Thermal/StabFrame.lean)).
5. The discriminant inequalities come from Hadamard's inequality for the Takenaka–Malmquist basis and a Vandermonde determinant ([Discriminant](LogGas/Discriminant.lean)).
6. [GasStatic](GasStatic.lean), [GasThermalCircle](GasThermalCircle.lean) and [GasThermalLine](GasThermalLine.lean) rewrite the theorems of the two libraries in the notation of the statements.

## Relation to earlier work

For $N=1$ all bounds reduce to the logarithmic Hardy–Littlewood–Sobolev inequality in dimension one with the constant and the equality cases of Carlen and Loss ([1992](https://doi.org/10.1007/BF01895706)). Lieb and Oxford proved the first inequality of this type, for the Coulomb energy in dimension three ([1981](https://doi.org/10.1002/qua.560190306)). For the logarithmic gas in an external potential Sandier and Serfaty found the corresponding energy as $N\to\infty$ ([arXiv:1303.2968](https://arxiv.org/abs/1303.2968)). This shows that $\log2\pi$ is the right constant in the limit. For $\beta=2$ the free energy bound is dual to Szegő's inequality for Toeplitz determinants. Gorbunov proved a related inequality with constant weight for $\beta\le2$ and every $N$ ([arXiv:2510.15172](https://arxiv.org/abs/2510.15172)). The normalising constant of the circular ensemble was conjectured by Dyson and proved by Gunson and by Wilson. The proof here follows Good. That the energy at given density is least for the monotone arrangement of the particles goes back to Colombo, De Pascale and Di Marino, and Gerolin, Kausamo and Rajala extended it to costs that are unbounded below ([arXiv:1805.00880](https://arxiv.org/abs/1805.00880)). Carvalho Corso gave a criterion that includes the logarithm on the circle ([arXiv:2604.09908](https://arxiv.org/abs/2604.09908)).

Di Marino announced one-dimensional Lieb–Oxford results in 2016 and 2019, and Berman announced a companion paper with bounds on the line. We could not compare our results with this unpublished work. The paper has a full list of references. Searches of the web and arXiv up to 27 December 2026 found no other statement of these inequalities for fixed $N\ge2$. That does not prove that there is none.

Other Lean projects treat other questions about logarithmic gases, among them the modules [BetaGas in Tau Ceti](https://github.com/TauCetiProject/TauCeti) and [log-gas-lean](https://github.com/ZaytaM/log-gas-lean).

## Reproduce locally

With Git and elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.1 and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The seventeen deliberate placeholders in Challenge produce warnings. Comparator checks the two modules against each other and allows only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone does not make that comparison.

The Zenodo archive holds the version of the two libraries that the paper describes, with the interval programs for the supplement. This version uses the Lean module system. The mathematics is the same.

## Origin and credit

Mohan Kolli directed the work. Anthropic's Claude wrote the library LogGas, the statements in Challenge.lean and the Gas modules. OpenAI's Codex wrote the library Thermal. No human specialist has read the statements or the proofs. See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE) and [LICENSE](../../LICENSE).
