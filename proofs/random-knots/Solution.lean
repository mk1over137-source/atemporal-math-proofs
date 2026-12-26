-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import PetalCasson
public import PetalMean
public import PetalTheorem

/-!
# A limit law for random petal diagrams

The two general theorems and the limit law for the Casson invariant are from Mohan Kolli,
https://hexagonmath.org/2612.08006v1. The paper does not contain `casson_facts` and `casson_trefoil`.
The formula in `mean_casson` is due to Even-Zohar, Hass, Linial and Nowik.

A petal diagram with `2 n + 1` petals is given by a permutation, which says in which order the strands
lie above each other at the center. Even-Zohar, Hass, Linial and Nowik conjectured that a knot
invariant of finite type and order `m`, evaluated on a uniformly random petal diagram and divided by
`n ^ m`, converges in law (arXiv:1411.3308, Conjecture 5).

**The general theorem.** `petal_limit_law` proves the conclusion of this conjecture for every family of
functions with the three properties in `FiniteTypeFacts`. For knot invariants this is a conditional
statement. Knots, isotopy and finite type invariants are not defined here. That the values of an
invariant of finite type and order at most `m` on the star diagrams, the closed polygons with
`2 n + 1` straight strands, have the three properties is known and not proved here.
* `alternating` is the condition that defines order at most `m`, here only for the star diagrams.
* `rotate` is a move of petal diagrams from Adams et al., arXiv:1311.0526, after Definition 2.
* `remove` is a move from Colton, Glover, Hughes and Sandberg, arXiv:1812.08930, Corollary 5.

**The Casson invariant.** For one invariant the three properties are proved. `casson` is the formula of
Polyak and Viro (Internat. Math. Res. Notices 1994, no. 11, 445–453), written out for the star
diagrams as in arXiv:1411.3308, Lemma 8 and Proposition 10. By `casson_facts` it has the three
properties with `m = 2`, so `casson_limit_law` has no hypothesis. That the formula computes the Casson
invariant of the knot is cited and not proved here.

The definitions are in the modules imported here. They are the same as in `Challenge.lean`.
-/

@[expose] public section

namespace RandomPetal

open Petal Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

/-- **The limit law.** Let `V` have the three properties with the number `m`. For a uniformly random
petal diagram with `2 n + 1` petals, the law of `V / n ^ m` converges weakly to a probability measure
`μ` on the real line. All moments of `μ` exist, and the moments of `V / n ^ m` converge to them. The
measure is not described further. It is a point mass, for example, if `V` also has the three
properties with `m - 1`. -/
theorem petal_limit_law {m : ℕ} {V : ∀ n, Choice (2 * n + 1) → ℝ} (hV : FiniteTypeFacts m V) :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ mean n fun c ↦ f (V n c / (n : ℝ) ^ m)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure ℝ)))) ∧
      ∀ k : ℕ, Integrable (fun x ↦ x ^ k) (μ : Measure ℝ) ∧
        Tendsto (fun n ↦ mean n fun c ↦ (V n c / (n : ℝ) ^ m) ^ k) atTop
          (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))) :=
  Petal.petal_limit_law hV

/-- **The moments are polynomials.** The mean of `V ^ k` over all petal diagrams with `2 n + 1` petals
is a polynomial in `n` of degree at most `k m`. -/
theorem petal_moment_polynomial {m : ℕ} {V : ∀ n, Choice (2 * n + 1) → ℝ} (hV : FiniteTypeFacts m V)
    (k : ℕ) : ∃ P : Polynomial ℝ, P.natDegree ≤ k * m ∧
      ∀ n : ℕ, mean n (fun c ↦ V n c ^ k) = P.eval (n : ℝ) := by
  refine ⟨∑ s ∈ range (k * m + 1), Polynomial.C ((∫ ω, loopSum (fun n c ↦ V n c ^ k) (range s) ω ∂law)
    / (s.factorial : ℝ)) * descPochhammer ℝ s, ?_, fun n ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    exact Nat.lt_succ_iff.1 (mem_range.1 hs)
  · rw [hV.moment_eq k n, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp

/-- **The Casson invariant** has the three properties with `m = 2`. -/
theorem casson_facts : FiniteTypeFacts 2 (fun _ c ↦ (casson c : ℝ)) :=
  Petal.casson_facts

/-- **The limit law for the Casson invariant.** For a uniformly random petal diagram with `2 n + 1`
petals, the law of the Casson invariant divided by `n ^ 2` converges weakly, and all moments converge.
The limit has mean `1 / 24`. It is not a point mass, because the second moment tends to `7 / 960` by
arXiv:1411.3308. That is not proved here. -/
theorem casson_limit_law :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ mean n fun c ↦ f (casson c / (n : ℝ) ^ 2)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure ℝ)))) ∧
      (∀ k : ℕ, Integrable (fun x ↦ x ^ k) (μ : Measure ℝ) ∧
        Tendsto (fun n ↦ mean n fun c ↦ (casson c / (n : ℝ) ^ 2) ^ k) atTop
          (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) ∧
      ∫ x, x ∂(μ : Measure ℝ) = 1 / 24 := by
  obtain ⟨μ, h1, h2⟩ := petal_limit_law casson_facts
  refine ⟨μ, h1, h2, ?_⟩
  have h3 := (h2 1).2
  simp only [pow_one] at h3
  refine tendsto_nhds_unique h3 ?_
  have h4 : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) / 24) atTop (𝓝 ((1 - 0) / 24)) :=
    (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).div_const _
  rw [sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h5 : (n : ℝ) ≠ 0 := by positivity
  have h6 := Petal.mean_casson n
  have h7 : (mean n fun c ↦ (casson c : ℝ) / (n : ℝ) ^ 2)
      = (mean n fun c ↦ (casson c : ℝ)) / (n : ℝ) ^ 2 := by
    simp only [mean, ← sum_div]
    ring
  rw [h7, h6]
  field_simp

/-- The mean of the Casson invariant over all petal diagrams with `2 n + 1` petals. This formula is due
to Even-Zohar, Hass, Linial and Nowik. -/
theorem mean_casson (n : ℕ) : mean n (fun c ↦ (casson c : ℝ)) = n * (n - 1) / 24 :=
  Petal.mean_casson n

/-- The petal diagram with the heights `0, 2, 4, 1, 3` is a trefoil, and its Casson invariant is `1`. -/
theorem casson_trefoil : casson (ofHeights ![0, 2, 4, 1, 3]) = 1 :=
  Petal.casson_trefoil

end RandomPetal
