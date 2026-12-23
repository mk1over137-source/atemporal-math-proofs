-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBase

@[expose] public section

/-! # Sign of the axial dipole flux

The numerator of the flux is strictly decreasing as a function of axial
height throughout the sphere. A cut at its zero separates values of any
ordered function and controls the integral for a measure with zero net flux.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace

variable {n : ℕ} {R r t : ℝ} {x e : Space n} {u : Space n → ℝ}

/-- Quadratic numerator of the scaled normal derivative. -/
def fluxNumerator (n : ℕ) (R r z : ℝ) : ℝ :=
  ((n : ℝ) - 2) * r * z ^ 2 - (n - 1 : ℝ) * (R ^ 2 + r ^ 2) * z + n * r * R ^ 2

/-- Outward normal derivative multiplied by the sphere radius. -/
def dipoleFlux (R r : ℝ) (e x : Space n) : ℝ :=
  fluxNumerator n R r ⟪x, e⟫_ℝ / ‖x - r • e‖ ^ (n + 2)

/-- The denominator is positive throughout any sphere strictly outside the pole. -/
theorem flux_distance_pos (hr : 0 ≤ r) (hR : r < R) (he : ‖e‖ = 1) (hx : ‖x‖ = R) :
    0 < ‖x - r • e‖ := by
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le x (r • e))
  rwa [hx, norm_smul_of_nonneg hr, he, mul_one, sub_pos]

/-- The quadratic term cannot reverse the slope before the far endpoint. -/
private theorem flux_decreases (hn : 2 ≤ n) (hr : 0 ≤ r) (hR : 0 < R) :
    StrictAntiOn (fluxNumerator n R r) (Iic R) := by
  intro x hx y hy hxy
  have hd : r * (x + y) ≤ R ^ 2 + r ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (show x ≤ R from hx)
      (show y ≤ R from hy)) hr).trans ?_
    linarith only [sq_nonneg (R - r)]
  have hn' : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hp : 0 < ((n : ℝ) - 1) * (R ^ 2 + r ^ 2) - (n - 2 : ℝ) * r * (x + y) := by
    linarith only [mul_le_mul_of_nonneg_left hd hn', sq_pos_of_pos hR, sq_nonneg r]
  unfold fluxNumerator
  linarith only [mul_pos (sub_pos.mpr hxy) hp]

/-- There is a single transition from positive to negative flux.
Its height belongs to the nonnegative half of the sphere. -/
theorem dipoleFlux_sign (hn : 2 ≤ n) (hr : 0 ≤ r) (hR : r < R) (he : ‖e‖ = 1) :
    ∃ c ∈ Ico (0 : ℝ) R, ∀ x : Space n, ‖x‖ = R →
      (0 < dipoleFlux R r e x ↔ ⟪x, e⟫_ℝ < c) ∧
      (dipoleFlux R r e x < 0 ↔ c < ⟪x, e⟫_ℝ) := by
  have hp := hr.trans_lt hR
  have h₀ : 0 ≤ fluxNumerator n R r 0 := by
    simp only [fluxNumerator, zero_pow two_ne_zero, mul_zero, sub_zero, zero_add]
    positivity
  have h₁ : fluxNumerator n R r R < 0 := by
    have hn' : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
    unfold fluxNumerator
    linarith only [mul_pos (mul_pos hn' hp) (sq_pos_of_pos (sub_pos.mpr hR))]
  have hc : Continuous (fluxNumerator n R r) := by unfold fluxNumerator; fun_prop
  obtain ⟨c, hc', hz⟩ := intermediate_value_Icc' hp.le hc.continuousOn
    (show (0 : ℝ) ∈ _ from ⟨h₁.le, h₀⟩)
  refine ⟨c, ⟨hc'.1, hc'.2.lt_of_ne (fun h => h₁.ne (h ▸ hz))⟩, fun x hx => ?_⟩
  have hd := pow_pos (flux_distance_pos hr hR he hx) (n + 2)
  have hl : ⟪x, e⟫_ℝ ∈ Iic R := by
    have h := norm_inner_le_norm (𝕜 := ℝ) x e
    rw [he, hx, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hs := flux_decreases hn hr hp
  rw [dipoleFlux, div_pos_iff_of_pos_right hd, div_neg_iff]
  simp only [not_lt.mpr hd.le, and_false, false_or, and_true, hd]
  exact ⟨by simpa only [hz] using hs.lt_iff_gt (a := c) hc'.2 hl,
    by simpa only [hz] using hs.lt_iff_gt (b := c) hl hc'.2⟩

/-- A constant separating the values on the two sides of the flux threshold. -/
private theorem flux_separator (hn : 2 ≤ n) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hR : r < R) (he : ‖e‖ = 1) (hu : Ordered r t e u) :
    ∃ a : ℝ, ∀ x : Space n, ‖x‖ = R →
      u x * dipoleFlux R r e x ≤ a * dipoleFlux R r e x := by
  obtain ⟨c, hc, hs⟩ := dipoleFlux_sign hn hr hR he
  let A := u '' {x | ‖x‖ = R ∧ ⟪x, e⟫_ℝ ≤ c}
  have hp := (hr.trans_lt hR).le
  have hne : A.Nonempty := by
    refine ⟨u (-(R • e)), -(R • e), ⟨?_, ?_⟩, rfl⟩
    · rw [norm_neg, norm_smul_of_nonneg hp, he, mul_one]
    · rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      exact (neg_nonpos.mpr hp).trans hc.1
  have hub (x : Space n) (hx : ‖x‖ = R) (hz : c ≤ ⟪x, e⟫_ℝ) : u x ∈ upperBounds A := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    apply hu 0 ⟨neg_nonpos.mpr ht, hr⟩ x y _ (hy'.trans hz)
    rw [zero_smul, sub_zero, sub_zero, hx, hy]
  have hb : BddAbove A := by
    refine ⟨_, hub (R • e) ?_ ?_⟩
    · rw [norm_smul_of_nonneg hp, he, mul_one]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      exact hc.2.le
  refine ⟨sSup A, fun x hx => ?_⟩
  rcases lt_trichotomy (dipoleFlux R r e x) 0 with h | h | h
  · exact mul_le_mul_of_nonpos_right (csSup_le hne (hub x hx ((hs x hx).2.mp h).le)) h.le
  · rw [h, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right
      (le_csSup hb ⟨x, ⟨hx, ((hs x hx).1.mp h).le⟩, rfl⟩) h.le

/-- For any parametrized sphere with zero net flux, pairing with an ordered
function gives a nonpositive flux. -/
theorem dipoleFlux_nonpos {X : Type*} [MeasurableSpace X] {μ : Measure X} {x : X → Space n}
    (hn : 2 ≤ n) (hr : 0 ≤ r) (ht : 0 ≤ t) (hR : r < R) (he : ‖e‖ = 1)
    (hu : Ordered r t e u) (hx : ∀ᵐ w ∂μ, ‖x w‖ = R)
    (hi : Integrable (fun w => dipoleFlux R r e (x w)) μ)
    (hiu : Integrable (fun w => u (x w) * dipoleFlux R r e (x w)) μ)
    (h0 : (∫ w, dipoleFlux R r e (x w) ∂μ) = 0) :
    (∫ w, u (x w) * dipoleFlux R r e (x w) ∂μ) ≤ 0 := by
  obtain ⟨a, ha⟩ := flux_separator hn hr ht hR he hu
  refine (integral_mono_ae hiu (hi.const_mul a) ?_).trans_eq ?_
  · filter_upwards [hx] with w hw using ha (x w) hw
  · rw [integral_const_mul, h0, mul_zero]

end Weighted
