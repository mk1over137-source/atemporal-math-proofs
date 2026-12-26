-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude and OpenAI Codex.
module

public import PetalGrowth
public import PetalValues
public import PetalStarPolygon
public import StretchAiry
public import StretchMain

/-!
# Counting cancellable petal permutations: the proofs

The statements are those of `Challenge.lean`. The definitions are in `PetalDefinitions.lean`, which
repeats those of `Challenge.lean` word for word.
-/

@[expose] public section

/-! ## The theorems -/

namespace CancellablePetal

open Finset PetalCyclic PetalAmbient Stretched Filter
open scoped Topology PowerSeries

/-- The meaning of `Neighbours`: one of the two open arcs between `a` and `b` contains no other entry
of `S`. -/
theorem neighbours_iff {α : Type*} [DecidableEq α] {r : α → ℕ} (hr : Function.Injective r)
    (S : Finset α) {a b : α} (hne : a ≠ b) :
    Neighbours r S a b ↔
      (∀ u ∈ cut S a b, ¬turn (r a) (r u) (r b)) ∨
      (∀ u ∈ cut S a b, ¬turn (r b) (r u) (r a)) :=
  PetalCyclic.neighbours_iff hr S hne

/-- **The first values.** -/
theorem values : F 1 = 1 ∧ F 3 = 6 ∧ F 5 = 110 ∧ F 7 = 3934 ∧ F 9 = 223470 ∧
    F 11 = 17896406 ∧ F 13 = 1871944750 :=
  PetalValues.values

/-- **The recurrence.** Let `Φ = x (1 + x²) / (1 - x²)` and `Ψ = 2 x² / (1 - x²)`. For odd `N ≥ 3`

`2 N = ∑_{t=1}^N (-1)^(N-t) (N² / t²) ∑_{s odd} C(t,s) (t! / s!) F_s [x^N] Φ^s Ψ^(t-s)`.

The term with `t = N` is `F N`, so this determines `F N` from the values at smaller odd numbers. -/
theorem recurrence (N : ℕ) (h : 3 ≤ N) (odd : Odd N) (Φ Ψ : ℤ⟦X⟧)
    (hΦ : Φ * (1 - PowerSeries.X ^ 2) = PowerSeries.X * (1 + PowerSeries.X ^ 2))
    (hΨ : Ψ * (1 - PowerSeries.X ^ 2) = 2 * PowerSeries.X ^ 2) :
    (2 : ℚ) * N = ∑ t ∈ Icc 1 N, (-1 : ℚ) ^ (N - t) * ((N : ℚ) ^ 2 / (t : ℚ) ^ 2 *
      ∑ s ∈ range (t + 1) with Odd s, (t.choose s : ℚ) * ((t.factorial : ℚ) / s.factorial) * F s *
        (PowerSeries.coeff N (Φ ^ s * Ψ ^ (t - s)) : ℤ)) := by
  have hU : Φ = PetalSeries.U := by
    calc Φ = Φ * (1 - PowerSeries.X ^ 2) * PetalSeries.geom := by
          rw [mul_assoc, mul_comm _ PetalSeries.geom, PetalSeries.geom_inv, mul_one]
      _ = PetalSeries.U := by rw [hΦ, PetalSeries.U]; ring
  have hV : Ψ = PetalSeries.V := by
    calc Ψ = Ψ * (1 - PowerSeries.X ^ 2) * PetalSeries.geom := by
          rw [mul_assoc, mul_comm _ PetalSeries.geom, PetalSeries.geom_inv, mul_one]
      _ = PetalSeries.V := by rw [hΨ, PetalSeries.V]
  rw [PetalRecurrence.cycliccount N h odd, hU, hV]
  simp only [sum_filter]
  refine sum_nbij' (· + 1) (· - 1) ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · exact fun j hj => mem_Icc.mpr ⟨Nat.le_add_left 1 j, mem_range.mp hj⟩
  · exact fun t ht => mem_range.mpr (by have := mem_Icc.mp ht; omega)
  · exact fun t ht => Nat.sub_add_cancel (mem_Icc.mp ht).1

/-- **The growth rate** is `27`. -/
theorem growth :
    Tendsto (fun n : ℕ => ((F (2 * n + 1) : ℝ) / n.factorial) ^ ((n : ℝ)⁻¹)) atTop (𝓝 27) :=
  PetalGrowth.growth

/-- A bound with binomial coefficients for every `n`. -/
theorem finite_bound (n : ℕ) :
    F (2 * n + 1) ≤ (2 * n + 1) * 4 ^ n * n.factorial * (3 * n).choose n ∧
      (2 * n + 1) * 4 ^ n * n.factorial * (3 * n).choose n ≤ (2 * n + 1) * 27 ^ n * n.factorial := by
  refine ⟨PetalGrowth.finite n, ?_⟩
  rw [mul_right_comm _ n.factorial, mul_assoc (2 * n + 1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (PetalUpper.base_bound n))

/-- There is a solution of Airy's equation as in `IsAiry`, and its zero is `-2.3381...`. -/
theorem airy_exists : ∃ (A : ℝ → ℝ) (a : ℝ), IsAiry A a ∧ -2.33811 < a ∧ a < -2.3381 := by
  obtain ⟨A, a, h, -⟩ := exists_airy
  exact ⟨A, a, h, airy_zero_bounds h⟩

/-- Two solutions as in `IsAiry` have the same zero and differ by a positive factor. -/
theorem airy_unique {A B : ℝ → ℝ} {a b : ℝ} (hA : IsAiry A a) (hB : IsAiry B b) :
    a = b ∧ ∃ c : ℝ, 0 < c ∧ ∀ x, B x = c * A x :=
  ⟨Stretched.airy_unique hA hB, airy_proportional hA hB⟩

/-- **The constant of the stretched exponential.** The number `F (2 n + 1)` is
`27 ^ n n! exp (K a n ^ (1 / 3) + o (n ^ (1 / 3)))` with `K = 3 (3 / 16) ^ (1 / 3)` and the largest zero
`a` of the Airy function. The constant `K a` is `-4.0147`, rounded to four decimals. -/
theorem stretched_exponential {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) :
    Tendsto (fun n : ℕ => Real.log ((F (2 * n + 1) : ℝ) / (27 ^ n * n.factorial)) /
      (n : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 (airyScale * a)) ∧
    -4.01473 < airyScale * a ∧ airyScale * a < -4.01468 :=
  ⟨airy_limit h, airy_constant_bounds h⟩

/-- **Explicit bounds for every `n`.** The exponent `6 log 2 / log (3 / 2)` is about `10.257`. The
constants `20` and `2` are not optimal. -/
theorem explicit_bounds (n : ℕ) :
    (2 * n + 1 : ℝ) ^ (1 - 6 * Real.log 2 / Real.log (3 / 2)) *
        (27 ^ n * n.factorial * Real.exp (-20 * (n : ℝ) ^ ((1 : ℝ) / 3))) ≤ F (2 * n + 1) ∧
      (F (2 * n + 1) : ℝ) ≤ 3 * Real.exp 6 * (2 * n + 1) ^ 2 * 27 ^ n * n.factorial *
        Real.exp (-2 * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
  Stretched.count n

/-- The star polygon of a permutation of at least three entries is an embedded circle. -/
theorem star_circle {n : ℕ} (hn : n ≠ 0) (w : Equiv.Perm (Fin (2 * n + 1))) :
    ∃ f : Circle → Sphere, Topology.IsEmbedding f ∧ Set.range f = star w := by
  rw [star_eq hn]
  exact CyclicTips.regular_embedding w

/-- **Cancellable permutations give the unknot.** An ambient isotopy of the three-sphere takes the star
polygon of a cancellable permutation of at least three entries onto a great circle. For one entry the
star polygon is a point. -/
theorem cancellable_unknot {n : ℕ} (hn : n ≠ 0) {w : Equiv.Perm (Fin (2 * n + 1))}
    (hw : Cancellable w) : AmbientIsotopic (star w) greatCircle := by
  rw [star_eq hn]
  exact CyclicTips.regular_unknot hw

end CancellablePetal
