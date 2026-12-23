/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.ScalarComparison
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Module

/-!
The metric step of the three-label proof, conditional on the binary distance theorem.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ThreeLabel

noncomputable section

/-- Monotonicity of the scalar function from the binary distance theorem. -/
theorem binary_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / Real.sqrt (1 + x ^ 2) ≤ y / Real.sqrt (1 + y ^ 2) := by
  have hy := hx.trans hxy
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [pow_le_pow_left₀ hx hxy 2]

/-- Align a complex coordinate, including the zero coordinate. -/
theorem align (z : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The binary distance estimate for a set N and two
distinguished vectors in an arbitrary complex inner product space. -/
def BinaryEstimate (N : Set H) (e f : H) : Prop :=
  ∀ α : ℂ, ‖α‖ / Real.sqrt (1 + ‖α‖ ^ 2) ≤ Metric.infDist (α • e + f) N

/-- The triangle bound used by the scalar comparison. The moving tensor is
e + f − t X, where e and f stand for the two binary diagonal basis vectors. -/
theorem triangle_input {N : Set H} {e f X : H} {t : ℝ}
    (bin : BinaryEstimate N e f) (he : ‖e‖ = 1) (hX : ‖X‖ = 1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t) / Real.sqrt (2 - 2 * t + t ^ 2) ≤
      Metric.infDist (e + f - (t : ℂ) • X) N + t * Real.sqrt (2 * (1 - ‖⟪X, e⟫_ℂ‖)) := by
  obtain ⟨ζ, hζ, hz⟩ := align ⟪X, e⟫_ℂ
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀]
  have hm : 1 - t ≤ ‖(1 : ℂ) - t * ζ‖ := by
    simpa only [norm_one, norm_mul, hnorm, hζ, mul_one] using
      norm_sub_norm_le (1 : ℂ) ((t : ℂ) * ζ)
  have hd : ‖X - ζ • e‖ ^ 2 = 2 * (1 - ‖⟪X, e⟫_ℂ‖) := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hz, RCLike.re_to_complex,
      Complex.ofReal_re, norm_smul, hζ, he, hX]
    ring
  have hdist : dist (((1 : ℂ) - t * ζ) • e + f) (e + f - (t : ℂ) • X) =
      t * Real.sqrt (2 * (1 - ‖⟪X, e⟫_ℂ‖)) := by
    rw [dist_eq_norm, show ((1 : ℂ) - t * ζ) • e + f - (e + f - (t : ℂ) • X) =
      (t : ℂ) • (X - ζ • e) by module, norm_smul, hnorm, ← hd, Real.sqrt_sq (norm_nonneg _)]
  rw [show 2 - 2 * t + t ^ 2 = 1 + (1 - t) ^ 2 by ring, ← hdist]
  exact ((binary_mono (sub_nonneg.mpr ht₁) hm).trans (bin _)).trans
    Metric.infDist_le_infDist_add_dist

/-- Estimate the mass p directly from the expansion in the chosen column. -/
theorem kept_mass {t S : ℝ} (ht : 0 ≤ t) (hS : 0 ≤ S) (z w : ℂ) :
    S * ‖1 + (t : ℂ) * (z + w)‖ ^ 2 ≤ S * (1 + t * (‖z‖ + ‖w‖)) ^ 2 := by
  apply mul_le_mul_of_nonneg_left _ hS
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (norm_add_le z w) ht)

/-- Conditional distance comparison in an arbitrary complex inner product space.
The cone enters only through its binary diagonal estimate. -/
theorem block_distance {N : Set H} {e f X : H} {t u : ℝ}
    (bin : BinaryEstimate N e f) (he : ‖e‖ = 1) (hX : ‖X‖ = 1)
    (pair : ProductPair ‖⟪X, e⟫_ℂ‖ ‖⟪X, f⟫_ℂ‖) (order : ‖⟪X, f⟫_ℂ‖ ≤ ‖⟪X, e⟫_ℂ‖)
    (hu : 0 ≤ u) (hut : u ^ 3 = t) (ht : t ≤ 1) :
    (1 + t * (‖⟪X, e⟫_ℂ‖ + ‖⟪X, f⟫_ℂ‖)) ^ 2 ≤
      Metric.infDist (e + f - (t : ℂ) • X) N ^ 2 + (1 + u ^ 2) ^ 3 / 2 :=
  scalar_comparison hu hut ht pair order (triangle_input bin he hX
    (by rw [← hut]; positivity) ht)

/-- Loss on the hard branch. The ratios lie in the closed unit interval,
so zero ratios pose no problem. The hypotheses state the block identities
and the lower bound on the discarded mass before any scalar estimates. -/
theorem metric_loss {N : Set H} {e f X : H} {r q w t S p loss : ℝ}
    (bin : BinaryEstimate N e f) (he : ‖e‖ = 1) (hX : ‖X‖ = 1)
    (pair : ProductPair ‖⟪X, e⟫_ℂ‖ ‖⟪X, f⟫_ℂ‖) (order : ‖⟪X, f⟫_ℂ‖ ≤ ‖⟪X, e⟫_ℂ‖)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (ht : t = r * q * w)
    (hS : S * ((1 + r ^ 2) * (1 + q ^ 2) * (1 + w ^ 2)) = 1)
    (hp : p = S * ‖1 + (t : ℂ) * (⟪X, e⟫_ℂ + ⟪X, f⟫_ℂ)‖ ^ 2)
    (hloss : 1 - p + S * Metric.infDist (e + f - (t : ℂ) • X) N ^ 2 ≤ loss) :
    1 / 2 ≤ loss := by
  have ht₀ : 0 ≤ t := ht.symm ▸ mul_nonneg (mul_nonneg hr.1 hq.1) hw.1
  have ht₁ : t ≤ 1 := by
    rw [ht]
    have hrq : r * q ≤ 1 := (mul_le_of_le_one_left hq.1 hr.2).trans hq.2
    exact (mul_le_of_le_one_left hw.1 hrq).trans hw.2
  have hSp := normalization_pos hS
  exact recovered_loss ht₀ ht₁ ht hS pair order (triangle_input bin he hX ht₀ ht₁)
    (hp.le.trans (kept_mass ht₀ hSp.le _ _)) hloss

end

end ThreeLabel
