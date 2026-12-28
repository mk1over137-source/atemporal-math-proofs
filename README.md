# Atemporal Research proofs

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Atemporal Research](https://atemporalresearch.org) · [Main repository](https://github.com/mk1over137-source/atemporal-math) · [Verification workflow](.github/workflows/palomar.yml)

Each paper has its own Lean project, pinned dependencies and Palomar comparison. Each project README and formalization.yaml explain the scope, limitations, contributors and use of AI.

| Paper | Lean project | Claims | Proof |
|---|---|---:|---|
| [Exact distance from the three-level GHZ state to the null cone](https://hexagonmath.org/2612.05987v1) | [ghz-null-cone](proofs/ghz-null-cone/) | [8](proofs/ghz-null-cone/Challenge.lean) | [Solution](proofs/ghz-null-cone/Solution.lean) |
| [Antipodal placement minimizes the Dirichlet energy of two plates in a ball](https://hexagonmath.org/2612.05601v1) | [two-plates](proofs/two-plates/) | [7](proofs/two-plates/Challenge.lean) | [Solution](proofs/two-plates/Solution.lean) |
| [A Lean proof of Yong Li’s Lieb–Oxford bound and a numerical refinement](https://hexagonmath.org/2612.05146v1) | [lieb-oxford-li](proofs/lieb-oxford-li/) | [3](proofs/lieb-oxford-li/Challenge.lean) | [Solution](proofs/lieb-oxford-li/Solution.lean) |
| [Sharp Dirichlet energy bounds for two-point oscillations of Lipschitz functions on nested balls](https://hexagonmath.org/2612.05614v1) | [lieb-oxford-neumann](proofs/lieb-oxford-neumann/) | [18](proofs/lieb-oxford-neumann/Challenge.lean) | [Solution](proofs/lieb-oxford-neumann/Solution.lean) |
| [Linking number, signature and writhe of random two-component two-bridge links](https://hexagonmath.org/2612.08000v1) | [writhe](proofs/writhe/) | [21](proofs/writhe/Challenge.lean) | [Solution](proofs/writhe/Solution.lean) |
| [Limit laws for finite type invariants of random knots](https://hexagonmath.org/2612.08006v1), the petal model, conditional on three stated properties and unconditional for the Casson invariant | [random-knots](proofs/random-knots/) | [6](proofs/random-knots/Challenge.lean) | [Solution](proofs/random-knots/Solution.lean) |
| [The number of cancellable petal permutations](https://hexagonmath.org/2612.08439v1) | [petal-count](proofs/petal-count/) | [11](proofs/petal-count/Challenge.lean) | [Solution](proofs/petal-count/Solution.lean) |
| [The sharp constant for reducing quantum state discrimination to pairs](https://hexagonmath.org/2612.08558v1) | [pairwise-errors](proofs/pairwise-errors/) | [11](proofs/pairwise-errors/Challenge.lean) | [Solution](proofs/pairwise-errors/Solution.lean) |
| [Local limits for the Casson invariant and knotting in spatial complete graphs](https://hexagonmath.org/2612.08551v1), straight embeddings, three of the nine statements conditional on two cited facts about the Casson invariant | [knotted-tours](proofs/knotted-tours/) | [9](proofs/knotted-tours/Challenge.lean) | [Solution](proofs/knotted-tours/Solution.lean) |
| [Sharp Lieb–Oxford and free-energy bounds for the one-dimensional log gas](https://hexagonmath.org/2612.09804v1) | [log-gas-1d](proofs/log-gas-1d/) | [17](proofs/log-gas-1d/Challenge.lean) | [Solution](proofs/log-gas-1d/Solution.lean) |
| [Pairwise FCC crystallization for localized radial interactions](https://atemporalresearch.org/pairwise-fcc) | [pairwise-fcc](proofs/pairwise-fcc/) | [8](proofs/pairwise-fcc/Challenge.lean) | [Solution](proofs/pairwise-fcc/Solution.lean) |

## Check a proof

Install Git and elan. Choose one project and run its build commands from that directory. For example, to build the GHZ proof from the repository root, run

```sh
cd proofs/ghz-null-cone
lake exe cache get
lake build Solution Challenge
```

Each Challenge file contains statement placeholders. The corresponding Solution imports the completed proofs. The FCC project uses a separate Palomar preflight on the fcc-v21 branch. The shared workflow checks the other ten projects. Each project has its own comparator.json. The workflow checks the formal statements and does not submit or register them.

## Attribution

See [LICENSE](LICENSE), [NOTICE](NOTICE) and the notices inside each proof directory. The original proof archives remain available through the project pages. The papers are licensed separately.
