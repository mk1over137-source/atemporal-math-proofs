-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import WritheStatement
public import WritheSums

/-!
# Linking number, signature and writhe of random two-component two-bridge links

Theorems from Mohan Kolli, https://hexagonmath.org/2612.08000v1.
A two-component two-bridge link with `c` crossings is chosen uniformly at random, and then a relative
orientation of its components. The theorems give the joint law of three integers: `M`, the sum of the
signs of the self-crossings in a reduced alternating diagram, `ξ`, the signature averaged over the two
relative orientations, and `λ`, the linking number. The signature is `ξ - λ`.

Links in space are not defined here. A link is given by a word in Conway's two twists `R` and `L`, and
its invariants are computed from the diagram that the word draws. The rules for ends, signs and
smoothings were read from the drawing by hand. A link and its mirror image count separately unless they
are isotopic. The following facts connect this model with links in space. They are not proved here.
* Conway: the closure of a word is the two-bridge link `S(p, q)` of `twoBridge`, and every two-bridge
  link is an `S(p, q)`. For a proof see Kauffman and Lambropoulou, arXiv:math/0212011. In our
  convention `S(3, 1)` is the right-handed trefoil. Some authors call it `S(3, -1)`.
* Schubert: `S(p, q)` and `S(p', q')` are isotopic as unoriented links exactly under the condition
  `Schubert`.
* The diagram of a word is reduced and alternating. This is proved in Section 2 of the paper.
* Kauffman, Murasugi, Thistlethwaite: such a diagram has the least number of crossings.
* Traczyk: the signature of such a diagram is `s_A - c_+ - 1`. This is the definition of `signature`
  here, in place of the signature of a Seifert matrix.
* Menasco, Thistlethwaite: `M` does not depend on the reduced alternating diagram.

The theorem `classical_sums` ties the model to `(p, q)` without the diagram. For every word with two
components, `signature` and `linking` are the sums that Shinohara and Tuler found for `S(p, q)`.

The definitions are in the modules imported here. They are the same as in `Challenge.lean`.
-/

@[expose] public section

namespace TwoBridge

open Writhe Filter Topology MeasureTheory ProbabilityTheory

/-! ### The model -/

/-- Every pair of coprime integers `0 < q < p` is `twoBridge w` for exactly one word `w`. This is about
the pair and not about the link: `S(p, q)` can be the same link as `S(p, q')`, and then the link comes
from two words, see `same_link_iff`. -/
theorem word_of_link (p q : ℕ) (h0 : 0 < q) (h1 : q < p) (h : p.Coprime q) :
    ∃! w, twoBridge w = (p, q) := existsUnique_word p q h0 h1 h

/-- The closure of a word has two components exactly when `p` is even. -/
theorem two_components_iff (w : Word) : TwoComponents w ↔ Even (twoBridge w).1 := twoComponents_iff_even w

/-- Two words give the same link, by Schubert's theorem, exactly when they are equal or reversed. -/
theorem same_link_iff (w w' : Word) :
    Schubert (twoBridge w) (twoBridge w') ↔ w' = w ∨ w' = w.reverse := schubert_iff w w'

/-- Two words of the same link have the same invariants. The permutation matches their relative
orientations. -/
theorem same_invariants (w w' : Word) (hw : TwoComponents w)
    (h : Schubert (twoBridge w) (twoBridge w')) :
    average w' = average w ∧ ∃ e : Equiv.Perm Bool, ∀ s,
      selfSum w' (e s) = selfSum w s ∧ linking w' (e s) = linking w s := by
  rcases (schubert_iff w w').1 h with rfl | rfl
  · exact ⟨rfl, Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩
  · have h' := twoComponents_reverse w hw
    refine ⟨average_reverse w hw, ⟨turn w, turn w.reverse, turn_reverse w hw, fun s => ?_⟩,
      fun s => ⟨selfSum_reverse w hw s, linking_reverse w hw s⟩⟩
    simpa only [List.reverse_reverse] using turn_reverse w.reverse h' s

/-- The two divisions by two in `linking` and `average` are exact, and reversing one component
changes the sign of the linking number. -/
theorem halves_exact (w : Word) (h : TwoComponents w) :
    (∀ s, 2 * linking w s = mixedSum w s) ∧ 2 * average w = signature w true + signature w false ∧
      linking w true = -linking w false := by
  have h1 := Writhe.signature_eq w true h
  have h2 := Writhe.signature_eq w false h
  have h3 : linking w true = -linking w false := linking_flip w h false
  exact ⟨fun s => two_mul_linking w s h, by omega, h3⟩

/-- The signature is the average signature minus the linking number. -/
theorem signature_eq (w : Word) (s : Bool) (h : TwoComponents w) :
    signature w s = average w - linking w s := Writhe.signature_eq w s h

/-- **The classical sums.** For every word with two components, the signature and the linking number of
its diagram are the sums of Shinohara and Tuler for `S(p, q)`, and for the other relative orientation
those for `S(p, q - p)`. These sums use only `p` and `q`. -/
theorem classical_sums (w : Word) (h : TwoComponents w) : ∃ s : Bool,
    signature w s = shinohara (twoBridge w).1 (twoBridge w).2 ∧
    linking w s = tuler (twoBridge w).1 (twoBridge w).2 ∧
    signature w (!s) = shinohara (twoBridge w).1 ((twoBridge w).2 - (twoBridge w).1) ∧
    linking w (!s) = tuler (twoBridge w).1 ((twoBridge w).2 - (twoBridge w).1) := Writhe.classical_sums w h

/-- The diagram of a word of length `n` has `n + 2` crossings. The two extreme smoothings give `2` plus
the number of letters `R` white circles and `2` plus the number of letters `L` black circles. So there
are two more circles than crossings, as there are for every connected alternating diagram. -/
theorem state_circles (w : Word) (s : Bool) :
    (crossings w s).length = w.length + 2 ∧
      whiteFaces w = 2 + w.count .R ∧ blackFaces w = 2 + w.count .L := ⟨length_crossings w s, whiteFaces_eq w, blackFaces_eq w⟩

/-- Twice the average signature is `-(M + D)`, where `D` is the number of letters `R` minus the number
of letters `L`. -/
theorem average_letters (w : Word) (s : Bool) (h : TwoComponents w) :
    2 * average w = -(selfSum w s + (w.count .R - w.count .L)) := two_mul_average w s h

/-- For `c ≥ 4` there are links with `c` crossings, and `prob` has total mass one. -/
theorem mass_one (c : ℕ) (hc : 4 ≤ c) :
    (links c).Nonempty ∧ prob (fun _ _ _ => True) c = 1 := Writhe.mass_one c hc

/-! ### Theorem 1, the joint law -/

/-- **The joint local limit theorem.** It holds uniformly over all values that satisfy two
congruences. -/
theorem joint_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ m x l : ℤ,
    m ≡ c [ZMOD 2] → l ≡ x + 1 [ZMOD 2] →
    |prob (fun M X Λ => M = m ∧ X = x ∧ Λ = l) c
      - 6 * √3 / (2 * Real.pi * c) ^ (3 / 2 : ℝ) *
        Real.exp (-(6 * x ^ 2 + 3 * l ^ 2 + 3 * (m + x) ^ 2) / (4 * c))|
      ≤ ε / (c : ℝ) ^ (3 / 2 : ℝ) := by
  simpa only [prob_eq_linkProb] using Writhe.joint_local_limit ε hε

/-- No other values occur. -/
theorem joint_support (c : ℕ) (hc : 2 ≤ c) (m x l : ℤ)
    (h : ¬(m ≡ c [ZMOD 2] ∧ l ≡ x + 1 [ZMOD 2])) :
    prob (fun M X Λ => M = m ∧ X = x ∧ Λ = l) c = 0 := by
  rw [prob_eq_linkProb]
  exact Writhe.joint_support c hc m x l h

/-- **Convergence in law.** The vector `(ξ, λ, M + ξ) / √c` converges in law to three independent
centred normal variables with variances `1/3`, `2/3` and `2/3`. -/
theorem joint_convergence (F : BoundedContinuousFunction (Fin 3 → ℝ) ℝ) :
    Tendsto (fun c => mean (fun m x l => F (rescaled c m x l)) c) atTop
      (𝓝 (∫ y, F y ∂limitLaw)) := by
  simpa only [mean_eq_linkMean] using Writhe.joint_convergence F

/-! ### Corollary 2, single invariants -/

/-- The local limit theorem for the signature `ξ - λ`, which is always odd. -/
theorem signature_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ s : ℤ, Odd s →
    |prob (fun _ X Λ => X - Λ = s) c
      - √(2 / (Real.pi * c)) * Real.exp (-s ^ 2 / (2 * c))| ≤ ε / √(c : ℝ) := by
  simpa only [prob_eq_linkProb] using Writhe.signature_local_limit ε hε

/-- The local limit theorem for the linking number. For `l = 0` it says that the linking number
vanishes with probability asymptotic to `√(3 / (4πc))`. -/
theorem linking_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ l : ℤ,
    |prob (fun _ _ Λ => Λ = l) c
      - √(3 / (4 * Real.pi * c)) * Real.exp (-(3 * l ^ 2) / (4 * c))| ≤ ε / √(c : ℝ) := by
  simpa only [prob_eq_linkProb] using Writhe.linking_local_limit ε hε

/-- The local limit theorem for the average signature. -/
theorem average_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ x : ℤ,
    |prob (fun _ X _ => X = x) c
      - √(3 / (2 * Real.pi * c)) * Real.exp (-(3 * x ^ 2) / (2 * c))| ≤ ε / √(c : ℝ) := by
  simpa only [prob_eq_linkProb] using Writhe.average_local_limit ε hε

/-! ### Proposition 8, second moments -/

/-- The variances of `M`, `ξ`, `λ` and the signature, with an explicit error that decays exponentially.
In the exponent `c / 2` is rounded down. The constant 3000 is not optimized, and the bounds say
something only for `c` of about 40 or more. -/
theorem variances (c : ℕ) (hc : 4 ≤ c) :
    |variance (fun m _ _ => m) c - (c - 14 / 3)| ≤ 3000 * c ^ 2 * (1 / 2) ^ (c / 2) ∧
    |variance (fun _ x _ => x) c - (c / 3 - 4 / 9)| ≤ 3000 * c ^ 2 * (1 / 2) ^ (c / 2) ∧
    |variance (fun _ _ l => l) c - (2 * c / 3 + 5 / 18 + 9 / 2 * (-1) ^ c)|
      ≤ 3000 * c ^ 2 * (1 / 2) ^ (c / 2) ∧
    |variance (fun _ x l => x - l) c - (c - 1 / 6 + 9 / 2 * (-1) ^ c)|
      ≤ 3000 * c ^ 2 * (1 / 2) ^ (c / 2) := by
  simpa only [variance_eq_linkVar] using variances_links c hc

/-! ### Theorem 10, the predicted writhe averaged over the orientations -/

/-- The average of the prediction of Cerf and Stasiak over the two relative orientations is
`(4 M - 6 ξ) / 7`. -/
theorem predicted_average (w : Word) (h : TwoComponents w) (s : Bool) :
    predicted w true + predicted w false = 2 * (4 * selfSum w s - 6 * average w) := by
  rw [← score_average w h s, score_eq w s h]

/-- The variance of `4 M - 6 ξ`, which by `predicted_average` is seven times the averaged prediction.
The error decays exponentially. In the exponent `c / 2` is rounded down. The constant is not optimized,
and the bound is smaller than the main term only from `c = 34` on. -/
theorem predicted_variance (c : ℕ) (hc : 4 ≤ c) :
    |variance (fun m x _ => 4 * m - 6 * x) c - (44 * c - 144)|
      ≤ 100000 * c ^ 2 * (1 / 2) ^ (c / 2) := by
  simpa only [variance_eq_linkVar] using score_variance_links c hc

/-- The local limit theorem for `4 M - 6 ξ`, which is always even. -/
theorem predicted_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ j : ℤ,
    |prob (fun M X _ => 4 * M - 6 * X = 2 * j) c
      - 1 / √(22 * Real.pi * c) * Real.exp (-j ^ 2 / (22 * c))| ≤ ε / √(c : ℝ) := by
  simpa only [prob_eq_linkProb] using score_local_limit ε hε

/-- The averaged prediction vanishes with probability asymptotic to `1 / √(22πc)`. -/
theorem predicted_zero : Tendsto (fun c : ℕ => prob (fun M X _ => 4 * M - 6 * X = 0) c
    / (1 / √(22 * Real.pi * c))) atTop (𝓝 1) := by
  simpa only [prob_eq_linkProb] using score_zero

end TwoBridge
