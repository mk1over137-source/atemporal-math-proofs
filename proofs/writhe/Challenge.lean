-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import Mathlib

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
-/

@[expose] public section

namespace Writhe

open Filter Topology MeasureTheory ProbabilityTheory

/-! ### Words, diagrams and crossings -/

/-- The two twists. `R` exchanges the ends at `b, c`, and `L` those at `c, d`. -/
inductive Letter
  | R
  | L
  deriving DecidableEq, Repr

open Letter

/-- A word is read from left to right. -/
abbrev Word := List Letter

/-- An end of a strand. -/
structure End where
  /-- The end belongs to the strand that joins `a` to `c` in the disc of the first crossing. -/
  first : Bool
  /-- The orientation leaves the disc at this end. -/
  out : Bool
  deriving DecidableEq, Repr

/-- The value `e` of the paper: `1` for an end pointing out of the disc, `-1` otherwise. -/
def End.val (e : End) : ℤ := if e.out then 1 else -1

/-- The ends at the four ports, clockwise from the upper left. -/
structure Disc where
  /-- The end at the upper left. -/
  a : End
  /-- The end at the upper right. -/
  b : End
  /-- The end at the lower right. -/
  c : End
  /-- The end at the lower left. -/
  d : End
  deriving DecidableEq, Repr

/-- A crossing of the closed diagram. -/
structure Crossing where
  /-- The sign, by the right-hand rule. -/
  sign : ℤ
  /-- Both strands belong to the same component, if the diagram has two components. -/
  self : Bool
  deriving DecidableEq, Repr

/-- The disc of the first crossing. The first strand leaves at `a`. The second strand leaves at
`b` if `s` is true, and at `d` otherwise. These are the two relative orientations. -/
def start (s : Bool) : Disc :=
  ⟨⟨true, true⟩, ⟨false, s⟩, ⟨true, false⟩, ⟨false, !s⟩⟩

/-- A twist exchanges two neighbouring ends, which keep their directions. -/
def Disc.twist (P : Disc) : Letter → Disc
  | R => { P with b := P.c, c := P.b }
  | L => { P with c := P.d, d := P.c }

/-- The crossing made by a twist, with its sign from the right-hand rule. When the closed
diagram has two components, they are the two strands of the first disc. -/
def Disc.crossing (P : Disc) : Letter → Crossing
  | R => ⟨P.b.val * P.c.val, P.b.first == P.c.first⟩
  | L => ⟨-(P.c.val * P.d.val), P.c.first == P.d.first⟩

/-- The first crossing, and the last one in the complementary disc. Both join `a` to `c` and
`b` to `d`. -/
def Disc.outer (P : Disc) : Crossing := ⟨-(P.a.val * P.b.val), P.a.first == P.b.first⟩

/-- The disc after all twists of a word. -/
def Disc.run : Disc → Word → Disc
  | P, [] => P
  | P, x :: w => (P.twist x).run w

/-- The crossings made by the twists of a word. -/
def Disc.twists : Disc → Word → List Crossing
  | _, [] => []
  | P, x :: w => P.crossing x :: (P.twist x).twists w

/-- All crossings of the closed diagram, from the first to the last. -/
def crossings (w : Word) (s : Bool) : List Crossing :=
  (start s).outer :: (start s).twists w ++ [((start s).run w).outer]

/-- The outside crossing joins `a` to `c`. The closed diagram has two components exactly when
these are the two ends of the same strand. -/
def TwoComponents (w : Word) : Prop :=
  ((start true).run w).c.first = ((start true).run w).a.first

instance (w : Word) : Decidable (TwoComponents w) := by unfold TwoComponents; infer_instance

/-- `M`, the sum of the signs of the self-crossings. -/
def selfSum (w : Word) (s : Bool) : ℤ :=
  (((crossings w s).filter fun x => x.self).map Crossing.sign).sum

/-- The sum of the signs of the crossings between different components. -/
def mixedSum (w : Word) (s : Bool) : ℤ :=
  (((crossings w s).filter fun x => !x.self).map Crossing.sign).sum

/-- `λ`, the linking number. The sum is even for two components. -/
def linking (w : Word) (s : Bool) : ℤ := mixedSum w s / 2

/-! ### The signature -/

/-- The two ways in which disjoint arcs join the four ports of the disc in pairs. -/
inductive Arcs
  | abcd
  | adbc
  deriving DecidableEq, Repr

/-- Smooth the crossing of one letter. The result is the new system of arcs and the number of
circles that close.

In every crossing inside the disc the overpass runs from the upper left to the lower right. The
`A`-smoothing merges the regions swept by the overpass when it turns counterclockwise, on the left
and on the right. So it joins the two upper ends and the two lower ends of the crossing, and the
other smoothing joins the two left ends and the two right ends. For `R` the old ends `b, c` are on
the left and the new ones on the right. For `L` the old ends `d, c` are above the new ones. -/
def Arcs.smooth (A : Bool) : Letter → Arcs → Arcs × ℕ
  | R, x => if A then (x, 0) else (adbc, if x = adbc then 1 else 0)
  | L, x => if A then (abcd, if x = abcd then 1 else 0) else (x, 0)

/-- The arcs left by the first crossing. The last one leaves the same arcs outside the disc. -/
def Arcs.outer (A : Bool) : Arcs := if A then abcd else adbc

/-- The circles closed by the twists of a word and by the last crossing. -/
def Arcs.circles (A : Bool) : Arcs → Word → ℕ
  | x, [] => if x = outer A then 2 else 1
  | x, l :: w => (x.smooth A l).2 + (x.smooth A l).1.circles A w

/-- `B`, the number of circles after every crossing receives its `A`-smoothing. In a reduced
alternating diagram these circles bound the black faces. The regions to the left and to the right of
the first crossing are white, and those above and below it are black. -/
def blackFaces (w : Word) : ℕ := (Arcs.outer true).circles true w

/-- `W`, the number of circles after every crossing receives the other smoothing. In a reduced
alternating diagram these circles bound the white faces. -/
def whiteFaces (w : Word) : ℕ := (Arcs.outer false).circles false w

/-- The number of positive crossings. -/
def positive (w : Word) (s : Bool) : ℤ := (crossings w s).countP fun x => 0 < x.sign

/-- `σ`, the signature, defined here by Traczyk's formula `s_A - c_+ - 1` for a reduced alternating
diagram and not by a Seifert matrix. That both agree is Traczyk's theorem, which is cited and not
proved. For two components `classical_sums` gives the value in terms of `(p, q)` alone. The value is
`-2` for the right-handed trefoil, the word `R` with `s` false. The other value of `s` does not
orient this knot. -/
def signature (w : Word) (s : Bool) : ℤ := blackFaces w - positive w s - 1

/-- `ξ`, the signature averaged over the two relative orientations. The sum is even for two
components. -/
def average (w : Word) : ℤ := (signature w true + signature w false) / 2

/-! ### Two-bridge links -/

/-- One step of the Euclidean algorithm, run backwards. -/
def grow : ℕ × ℕ → Letter → ℕ × ℕ
  | (u, v), R => (u + v, v)
  | (u, v), L => (u, u + v)

/-- Conway's fraction `u / v` of the tangle in the disc. -/
def fraction (w : Word) : ℕ × ℕ := w.foldl grow (1, 1)

/-- The parameters `(p, q)` of the two-bridge link `S(p, q)` obtained by closing a word. -/
def twoBridge (w : Word) : ℕ × ℕ := ((fraction w).1 + (fraction w).2, (fraction w).2)

/-- Schubert's condition for `S(p, q)` and `S(p', q')` to be isotopic as unoriented links. -/
def Schubert (x y : ℕ × ℕ) : Prop :=
  x.1 = y.1 ∧ (x.2 ≡ y.2 [MOD x.1] ∨ x.2 * y.2 ≡ 1 [MOD x.1])

instance (x y : ℕ × ℕ) : Decidable (Schubert x y) := by unfold Schubert; infer_instance

/-- All words of length `n`. -/
def words : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (words n).image (R :: ·) ∪ (words n).image (L :: ·)

/-- The words of length `n` whose closure has two components. -/
def W (n : ℕ) : Finset Word := (words n).filter TwoComponents

/-- Shinohara's sum for the signature of `S(p, q)` with `p` even and `q` odd. The sign is fixed so that
the positive Hopf link `S(2, 1)` has signature `-1`. The other relative orientation corresponds to
`q - p`. -/
def shinohara (p : ℕ) (q : ℤ) : ℤ := -∑ i ∈ Finset.Ico 1 p, ((i * q / p).negOnePow : ℤ)

/-- Tuler's sum for the linking number of `S(p, q)` with `p` even and `q` odd. The sign is fixed so
that the positive Hopf link `S(2, 1)` has linking number `1`. The other relative orientation
corresponds to `q - p`. -/
def tuler (p : ℕ) (q : ℤ) : ℤ := ∑ i ∈ Finset.range (p / 2), (((2 * i + 1) * q / p).negOnePow : ℤ)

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

/-! ### The limit law and the predicted writhe -/

/-- The vector `(ξ, λ, M + ξ) / √c`. Its coordinates become independent in the limit. -/
noncomputable def rescaled (c : ℕ) (m x l : ℤ) : Fin 3 → ℝ :=
  ![x / √(c : ℝ), l / √(c : ℝ), (m + x) / √(c : ℝ)]

/-- The variances of the limit. -/
noncomputable def limitVariance : Fin 3 → NNReal := ![1 / 3, 2 / 3, 2 / 3]

/-- Three independent centred normal variables with variances `1/3`, `2/3` and `2/3`. -/
noncomputable def limitLaw : Measure (Fin 3 → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (limitVariance i)

/-- Seven times the writhe `PWr` that Cerf and Stasiak predict for an ideal configuration of the link,
by the checkerboard formula `7 PWr = 7w + 3(W - B)`, which they attribute to D. Thurston. Here `w` is
the writhe of the diagram, the sum of all signs, and `W` and `B` are the numbers `whiteFaces` and
`blackFaces`. Ideal configurations themselves are not defined. -/
def predicted (w : Word) (s : Bool) : ℤ :=
  7 * ((crossings w s).map Crossing.sign).sum + 3 * ((whiteFaces w : ℤ) - blackFaces w)

end Writhe

namespace TwoBridge

open Writhe Filter Topology MeasureTheory ProbabilityTheory

/-! ### The model -/

/-- Every pair of coprime integers `0 < q < p` is `twoBridge w` for exactly one word `w`. This is about
the pair and not about the link: `S(p, q)` can be the same link as `S(p, q')`, and then the link comes
from two words, see `same_link_iff`. -/
theorem word_of_link (p q : ℕ) (h0 : 0 < q) (h1 : q < p) (h : p.Coprime q) :
    ∃! w, twoBridge w = (p, q) := by
  sorry

/-- The closure of a word has two components exactly when `p` is even. -/
theorem two_components_iff (w : Word) : TwoComponents w ↔ Even (twoBridge w).1 := by
  sorry

/-- Two words give the same link, by Schubert's theorem, exactly when they are equal or reversed. -/
theorem same_link_iff (w w' : Word) :
    Schubert (twoBridge w) (twoBridge w') ↔ w' = w ∨ w' = w.reverse := by
  sorry

/-- Two words of the same link have the same invariants. The permutation matches their relative
orientations. -/
theorem same_invariants (w w' : Word) (hw : TwoComponents w)
    (h : Schubert (twoBridge w) (twoBridge w')) :
    average w' = average w ∧ ∃ e : Equiv.Perm Bool, ∀ s,
      selfSum w' (e s) = selfSum w s ∧ linking w' (e s) = linking w s := by
  sorry

/-- The two divisions by two in `linking` and `average` are exact, and reversing one component
changes the sign of the linking number. -/
theorem halves_exact (w : Word) (h : TwoComponents w) :
    (∀ s, 2 * linking w s = mixedSum w s) ∧ 2 * average w = signature w true + signature w false ∧
      linking w true = -linking w false := by
  sorry

/-- The signature is the average signature minus the linking number. -/
theorem signature_eq (w : Word) (s : Bool) (h : TwoComponents w) :
    signature w s = average w - linking w s := by
  sorry

/-- **The classical sums.** For every word with two components, the signature and the linking number of
its diagram are the sums of Shinohara and Tuler for `S(p, q)`, and for the other relative orientation
those for `S(p, q - p)`. These sums use only `p` and `q`. -/
theorem classical_sums (w : Word) (h : TwoComponents w) : ∃ s : Bool,
    signature w s = shinohara (twoBridge w).1 (twoBridge w).2 ∧
    linking w s = tuler (twoBridge w).1 (twoBridge w).2 ∧
    signature w (!s) = shinohara (twoBridge w).1 ((twoBridge w).2 - (twoBridge w).1) ∧
    linking w (!s) = tuler (twoBridge w).1 ((twoBridge w).2 - (twoBridge w).1) := by
  sorry

/-- The diagram of a word of length `n` has `n + 2` crossings. The two extreme smoothings give `2` plus
the number of letters `R` white circles and `2` plus the number of letters `L` black circles. So there
are two more circles than crossings, as there are for every connected alternating diagram. -/
theorem state_circles (w : Word) (s : Bool) :
    (crossings w s).length = w.length + 2 ∧
      whiteFaces w = 2 + w.count .R ∧ blackFaces w = 2 + w.count .L := by
  sorry

/-- Twice the average signature is `-(M + D)`, where `D` is the number of letters `R` minus the number
of letters `L`. -/
theorem average_letters (w : Word) (s : Bool) (h : TwoComponents w) :
    2 * average w = -(selfSum w s + (w.count .R - w.count .L)) := by
  sorry

/-- For `c ≥ 4` there are links with `c` crossings, and `prob` has total mass one. -/
theorem mass_one (c : ℕ) (hc : 4 ≤ c) :
    (links c).Nonempty ∧ prob (fun _ _ _ => True) c = 1 := by
  sorry

/-! ### Theorem 1, the joint law -/

/-- **The joint local limit theorem.** It holds uniformly over all values that satisfy two
congruences. -/
theorem joint_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ m x l : ℤ,
    m ≡ c [ZMOD 2] → l ≡ x + 1 [ZMOD 2] →
    |prob (fun M X Λ => M = m ∧ X = x ∧ Λ = l) c
      - 6 * √3 / (2 * Real.pi * c) ^ (3 / 2 : ℝ) *
        Real.exp (-(6 * x ^ 2 + 3 * l ^ 2 + 3 * (m + x) ^ 2) / (4 * c))|
      ≤ ε / (c : ℝ) ^ (3 / 2 : ℝ) := by
  sorry

/-- No other values occur. -/
theorem joint_support (c : ℕ) (hc : 2 ≤ c) (m x l : ℤ)
    (h : ¬(m ≡ c [ZMOD 2] ∧ l ≡ x + 1 [ZMOD 2])) :
    prob (fun M X Λ => M = m ∧ X = x ∧ Λ = l) c = 0 := by
  sorry

/-- **Convergence in law.** The vector `(ξ, λ, M + ξ) / √c` converges in law to three independent
centred normal variables with variances `1/3`, `2/3` and `2/3`. -/
theorem joint_convergence (F : BoundedContinuousFunction (Fin 3 → ℝ) ℝ) :
    Tendsto (fun c => mean (fun m x l => F (rescaled c m x l)) c) atTop
      (𝓝 (∫ y, F y ∂limitLaw)) := by
  sorry

/-! ### Corollary 2, single invariants -/

/-- The local limit theorem for the signature `ξ - λ`, which is always odd. -/
theorem signature_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ s : ℤ, Odd s →
    |prob (fun _ X Λ => X - Λ = s) c
      - √(2 / (Real.pi * c)) * Real.exp (-s ^ 2 / (2 * c))| ≤ ε / √(c : ℝ) := by
  sorry

/-- The local limit theorem for the linking number. For `l = 0` it says that the linking number
vanishes with probability asymptotic to `√(3 / (4πc))`. -/
theorem linking_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ l : ℤ,
    |prob (fun _ _ Λ => Λ = l) c
      - √(3 / (4 * Real.pi * c)) * Real.exp (-(3 * l ^ 2) / (4 * c))| ≤ ε / √(c : ℝ) := by
  sorry

/-- The local limit theorem for the average signature. -/
theorem average_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ x : ℤ,
    |prob (fun _ X _ => X = x) c
      - √(3 / (2 * Real.pi * c)) * Real.exp (-(3 * x ^ 2) / (2 * c))| ≤ ε / √(c : ℝ) := by
  sorry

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
  sorry

/-! ### Theorem 10, the predicted writhe averaged over the orientations -/

/-- The average of the prediction of Cerf and Stasiak over the two relative orientations is
`(4 M - 6 ξ) / 7`. -/
theorem predicted_average (w : Word) (h : TwoComponents w) (s : Bool) :
    predicted w true + predicted w false = 2 * (4 * selfSum w s - 6 * average w) := by
  sorry

/-- The variance of `4 M - 6 ξ`, which by `predicted_average` is seven times the averaged prediction.
The error decays exponentially. In the exponent `c / 2` is rounded down. The constant is not optimized,
and the bound is smaller than the main term only from `c = 34` on. -/
theorem predicted_variance (c : ℕ) (hc : 4 ≤ c) :
    |variance (fun m x _ => 4 * m - 6 * x) c - (44 * c - 144)|
      ≤ 100000 * c ^ 2 * (1 / 2) ^ (c / 2) := by
  sorry

/-- The local limit theorem for `4 M - 6 ξ`, which is always even. -/
theorem predicted_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ j : ℤ,
    |prob (fun M X _ => 4 * M - 6 * X = 2 * j) c
      - 1 / √(22 * Real.pi * c) * Real.exp (-j ^ 2 / (22 * c))| ≤ ε / √(c : ℝ) := by
  sorry

/-- The averaged prediction vanishes with probability asymptotic to `1 / √(22πc)`. -/
theorem predicted_zero : Tendsto (fun c : ℕ => prob (fun M X _ => 4 * M - 6 * X = 0) c
    / (1 / √(22 * Real.pi * c))) atTop (𝓝 1) := by
  sorry

end TwoBridge
