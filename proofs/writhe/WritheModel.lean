-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import WritheWords

/-!
# Random links and the limit law

A link is the finite set of the words that represent it, and a mean over links is a sum over these
sets. These are the definitions behind the main theorems in `Solution.lean`.
-/

@[expose] public section

namespace Writhe

open MeasureTheory ProbabilityTheory

/-- The unoriented two-component two-bridge links with `c ≥ 2` crossings. A link and its mirror image
count separately unless they are isotopic. A link is the set of all words of length `c - 2` whose
closures are the same link by Schubert's theorem. For `c = 3` there is none. For `c < 2` the
subtraction `c - 2` gives `0`, so `links c` is `links 2`. No theorem is about these values. -/
def links (c : ℕ) : Finset (Finset Word) :=
  (W (c - 2)).image fun w => (W (c - 2)).filter fun w' => Schubert (twoBridge w) (twoBridge w')

/-- The mean of `f (M, ξ, λ)` for a uniform link in `links c` and a uniform relative orientation.
By `same_invariants` it does not matter that we also average over the words of the link. For `c = 3`
there are no links, and the mean is `0` by the convention for division by zero. -/
noncomputable def mean (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) : ℝ :=
  (∑ C ∈ links c, (∑ w ∈ C, ∑ s, f (selfSum w s) (average w) (linking w s)) / (2 * C.card))
    / (links c).card

/-- The probability that `(M, ξ, λ)` satisfies a condition. -/
noncomputable def prob (P : ℤ → ℤ → ℤ → Prop) [∀ m x l, Decidable (P m x l)] (c : ℕ) : ℝ :=
  mean (fun m x l => if P m x l then 1 else 0) c

/-- The variance of `f (M, ξ, λ)`. -/
noncomputable def variance (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) : ℝ :=
  mean (fun m x l => (f m x l - mean f c) ^ 2) c

/-- The vector `(ξ, λ, M + ξ) / √c`. Its coordinates become independent in the limit. -/
noncomputable def rescaled (c : ℕ) (m x l : ℤ) : Fin 3 → ℝ :=
  ![x / √(c : ℝ), l / √(c : ℝ), (m + x) / √(c : ℝ)]

/-- The variances of the limit. -/
noncomputable def limitVariance : Fin 3 → NNReal := ![1 / 3, 2 / 3, 2 / 3]

/-- Three independent centred normal variables with variances `1/3`, `2/3` and `2/3`. -/
noncomputable def limitLaw : Measure (Fin 3 → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (limitVariance i)

end Writhe
