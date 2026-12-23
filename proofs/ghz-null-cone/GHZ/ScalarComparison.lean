/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Scalar estimates for the three-level lower bound.

Theorems below concern real numbers. The reduction from unitary coordinates,
the null-cone geometry and the binary distance estimate are separate inputs.
-/

@[expose] public section

namespace ThreeLabel

noncomputable section

/-- Moduli of the two diagonal coefficients of a product of three binary unit vectors.
The six factors are real. Squaring makes their signs immaterial. -/
def ProductPair (c s : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ s ∧ ∃ a b e f g h : ℝ,
    a ^ 2 + b ^ 2 = 1 ∧ e ^ 2 + f ^ 2 = 1 ∧ g ^ 2 + h ^ 2 = 1 ∧
    c = a * e * g ∧ s = b * f * h

/-- A nonnegative cube root avoids fractional powers in the comparison. -/
theorem cube_root {t : ℝ} (ht : 0 ≤ t) : ∃ u : ℝ, 0 ≤ u ∧ u ^ 3 = t :=
  ⟨t ^ ((↑(3 : ℕ) : ℝ)⁻¹), Real.rpow_nonneg ht _,
    Real.rpow_inv_natCast_pow ht (by decide)⟩

/-- Three-factor arithmetic–geometric mean, with the geometric mean given by a cube. -/
theorem three_amgm {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (h : x ^ 3 = a * b * c) : 3 * x ≤ a + b + c := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by decide)).mp
  calc
    (3 * x) ^ 3 = 27 * (x ^ 3) := by ring
    _ = 27 * (a * b * c) := by rw [h]
    _ ≤ 27 * (a * b * c) +
        ((a + b - 2 * c) ^ 2 * (a + b + c / 4) + 27 * (a - b) ^ 2 * c / 4) :=
      le_add_of_nonneg_right (by positivity)
    _ = (a + b + c) ^ 3 := by ring

/-- Hölder for the diagonal coefficients, deduced by applying the previous bound twice. -/
theorem ProductPair.holder {c s x y : ℝ} (pair : ProductPair c s)
    (hx : x ^ 3 = c) (hy : y ^ 3 = s) : x ^ 2 + y ^ 2 ≤ 1 := by
  obtain ⟨_, _, a, b, e, f, g, h, hab, hef, hgh, h₁, h₂⟩ := pair
  have hx' : (x ^ 2) ^ 3 = a ^ 2 * e ^ 2 * g ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hx, h₁, mul_pow, mul_pow]
  have hy' : (y ^ 2) ^ 3 = b ^ 2 * f ^ 2 * h ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hy, h₂, mul_pow, mul_pow]
  have h₃ := three_amgm (sq_nonneg a) (sq_nonneg e) (sq_nonneg g) (sq_nonneg x) hx'
  have h₄ := three_amgm (sq_nonneg b) (sq_nonneg f) (sq_nonneg h) (sq_nonneg y) hy'
  linarith only [h₃, h₄, hab, hef, hgh]

/-- Once the larger coefficient is first, its deficit is controlled by the joint deficit. -/
theorem ProductPair.deficit {c s : ℝ} (pair : ProductPair c s) (hsc : s ≤ c) :
    c + 3 / 2 * s ≤ 1 ∧ 0 ≤ 1 - (c + s) ∧ 2 * (1 - c) ≤ 6 * (1 - (c + s)) := by
  obtain ⟨x, hx, hxc⟩ := cube_root pair.1
  obtain ⟨y, hy, hys⟩ := cube_root pair.2.1
  have hyx : y ≤ x := (pow_le_pow_iff_left₀ hy hx (show 3 ≠ 0 by decide)).mp
    (by rw [hys, hxc]; exact hsc)
  have hxy := pair.holder hxc hys
  have hsy : s ≤ x * (1 - x ^ 2) := calc
    s = y * y ^ 2 := by rw [← hys]; ring
    _ ≤ x * (1 - x ^ 2) := mul_le_mul hyx (by linarith only [hxy]) (sq_nonneg y) hx
  have h : c + 3 / 2 * s ≤ 1 := by
    linarith only [hsy, hxc, mul_nonneg (sq_nonneg (1 - x)) (show 0 ≤ 2 + x by positivity)]
  exact ⟨h, by linarith only [h, pair.2.1], by linarith only [h]⟩

/-- The three-ratio normalization forces a positive scale even at zero ratios. -/
theorem normalization_pos {r q w S : ℝ}
    (hS : S * ((1 + r ^ 2) * (1 + q ^ 2) * (1 + w ^ 2)) = 1) : 0 < S :=
  pos_of_mul_pos_left (zero_lt_one.trans_eq hS.symm) (by positivity)

/-- The inverse squared product of three corner entries controls the cubed factor. -/
theorem block_factor {r q w S u : ℝ}
    (hS : S * ((1 + r ^ 2) * (1 + q ^ 2) * (1 + w ^ 2)) = 1)
    (hu : u ^ 3 = r * q * w) : S * ((1 + u ^ 2) ^ 3 / 2) ≤ 1 / 2 := by
  have hSp := normalization_pos hS
  have h₁ : (u ^ 2) ^ 3 = r ^ 2 * q ^ 2 * w ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hu, mul_pow, mul_pow]
  have h₂ : (u ^ 4) ^ 3 = (r ^ 2 * q ^ 2) * (q ^ 2 * w ^ 2) * (w ^ 2 * r ^ 2) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hu]
    ring
  have h₃ := three_amgm (sq_nonneg r) (sq_nonneg q) (sq_nonneg w) (sq_nonneg u) h₁
  have h₄ := three_amgm (by positivity) (by positivity) (by positivity) (by positivity) h₂
  have h₅ : (1 + u ^ 2) ^ 3 ≤ (1 + r ^ 2) * (1 + q ^ 2) * (1 + w ^ 2) := by
    linarith only [h₁, h₃, h₄]
  linarith only [hS, mul_le_mul_of_nonneg_left h₅ hSp.le]

/-- Two polynomial comparisons. Clearing the denominators keeps both endpoints. -/
theorem rational_bound {u t : ℝ} (hu : 0 ≤ u) (hut : u ^ 3 = t) (ht : t ≤ 1) :
    (1 + t) ^ 2 - (1 + u ^ 2) ^ 3 / 2 ≤
      (1 - t) ^ 2 * (2 + t) / ((2 + 7 * t) * (2 - 2 * t + t ^ 2)) := by
  have ht₀ : 0 ≤ t := by rw [← hut]; positivity
  have hu₁ : u ≤ 1 := (pow_le_pow_iff_left₀ hu zero_le_one (show 3 ≠ 0 by decide)).mp
    (by rw [hut, one_pow]; exact ht)
  have hD : 0 < 2 - 2 * t + t ^ 2 := by linarith only [sq_nonneg (1 - t)]
  have hA : 0 < 2 * (1 + 8 * t) := by positivity
  have hB : 0 < (2 + 7 * t) * (2 - 2 * t + t ^ 2) := by positivity
  calc
    _ ≤ (1 - t) ^ 2 * (1 + 5 * t) / (2 * (1 + 8 * t)) := by
      apply (le_div_iff₀ hA).mpr
      apply sub_nonneg.mp
      rw [← hut]
      have := sub_nonneg.mpr hu₁
      calc
        0 ≤ 3 * u ^ 2 * (1 - u) ^ 3 * ((1 - u ^ 2) ^ 2 + 3 * u ^ 3) := by positivity
        _ = _ := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ hA hB).mpr
      apply sub_nonneg.mp
      have hQ : 0 ≤ 35 * t ^ 2 - 18 * t + 4 := by
        linarith only [sq_nonneg (35 * t - 9)]
      have := sub_nonneg.mpr ht
      calc
        0 ≤ (1 - t) ^ 3 * t * (35 * t ^ 2 - 18 * t + 4) := by positivity
        _ = _ := by ring

/-- Weighted Cauchy–Schwarz. Factoring out a common t before forming the
identity gives a valid bound even when the perturbation vanishes. -/
theorem weighted_square {t ε δ : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hε : 0 ≤ ε)
    (htri : (1 - t) / Real.sqrt (2 - 2 * t + t ^ 2) ≤ δ + t * Real.sqrt (6 * ε)) :
    (1 - t) ^ 2 * (2 + t) / ((2 + 7 * t) * (2 - 2 * t + t ^ 2)) ≤
      δ ^ 2 + t * (2 + t) * ε := by
  have hD : 0 < 2 - 2 * t + t ^ 2 := by linarith only [sq_nonneg (1 - t)]
  have ha : 0 ≤ (1 - t) / Real.sqrt (2 - 2 * t + t ^ 2) :=
    div_nonneg (sub_nonneg.mpr ht₁) (Real.sqrt_nonneg _)
  have h := pow_le_pow_left₀ ha htri 2
  rw [div_pow, Real.sq_sqrt hD.le] at h
  calc
    _ = (1 - t) ^ 2 / (2 - 2 * t + t ^ 2) * (2 + t) / (2 + 7 * t) := by
      rw [div_mul_eq_div_div_swap, div_mul_eq_mul_div]
    _ ≤ (δ + t * Real.sqrt (6 * ε)) ^ 2 * (2 + t) / (2 + 7 * t) := by gcongr
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < 2 + 7 * t)).mpr
      apply sub_nonneg.mp
      have hsq := Real.sq_sqrt (show 0 ≤ 6 * ε by positivity)
      calc
        0 ≤ t * (6 * δ - (2 + t) * Real.sqrt (6 * ε)) ^ 2 / 6 := by positivity
        _ = _ := by linear_combination (t * (2 + t) * (2 + 7 * t) / 6) * hsq

/-- The real comparison for the complementary block, with d = c + s.
The hypothesis on δ uses the product coefficient c before the epsilon estimate. -/
theorem scalar_comparison {t u c s δ : ℝ} (hu : 0 ≤ u) (hut : u ^ 3 = t) (ht : t ≤ 1)
    (pair : ProductPair c s) (hsc : s ≤ c)
    (htri : (1 - t) / Real.sqrt (2 - 2 * t + t ^ 2) ≤
      δ + t * Real.sqrt (2 * (1 - c))) :
    (1 + t * (c + s)) ^ 2 ≤ δ ^ 2 + (1 + u ^ 2) ^ 3 / 2 := by
  have ht₀ : 0 ≤ t := by rw [← hut]; positivity
  obtain ⟨_, hε, hclose⟩ := pair.deficit hsc
  have htri' := htri.trans (add_le_add (le_refl δ)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hclose) ht₀))
  have hbound := (rational_bound hu hut ht).trans (weighted_square ht₀ ht hε htri')
  have hrem : 0 ≤ t ^ 2 * (c + s) * (1 - (c + s)) :=
    mul_nonneg (mul_nonneg (sq_nonneg t) (add_nonneg pair.1 pair.2.1)) hε
  linarith only [hrem, hbound]

/-- End-to-end real loss estimate for a recovered block. S is determined by
the three ratios, p bounds the mass kept on the distinguished slice, and
loss includes the independent block contribution. -/
theorem recovered_loss {r q w t S c s δ p loss : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ht : t = r * q * w)
    (hS : S * ((1 + r ^ 2) * (1 + q ^ 2) * (1 + w ^ 2)) = 1)
    (pair : ProductPair c s) (hsc : s ≤ c)
    (htri : (1 - t) / Real.sqrt (2 - 2 * t + t ^ 2) ≤
      δ + t * Real.sqrt (2 * (1 - c)))
    (hp : p ≤ S * (1 + t * (c + s)) ^ 2)
    (hloss : 1 - p + S * δ ^ 2 ≤ loss) :
    1 / 2 ≤ loss := by
  obtain ⟨u, hu, hut⟩ := cube_root ht₀
  have hSp := normalization_pos hS
  have hblock := block_factor hS (hut.trans ht)
  have hscalar := mul_le_mul_of_nonneg_left (scalar_comparison hu hut ht₁ pair hsc htri) hSp.le
  linarith only [hblock, hscalar, hp, hloss]

end

end ThreeLabel
