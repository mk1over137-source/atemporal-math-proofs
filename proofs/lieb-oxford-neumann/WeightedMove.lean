-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBase

@[expose] public section

/-!
# Moving the lower obstacle

The pair integration adapts Mohan Kolli's Neumann proof in `HeatForcePair` and `HeatForce`.
For general profiles the plane halfway between the two centers exchanges the obstacles.
Order about the old center controls the new pair up to a Lipschitz error.
-/

noncomputable section

namespace Weighted

open MeasureTheory Set
open scoped InnerProductSpace NNReal

/-- The extra squared penalty for raising the obstacle decreases with the test value. -/
theorem hinge_antitone {p q u v : ℝ} (hpq : q ≤ p) (huv : u ≤ v) :
    max (p - v) 0 ^ 2 - max (q - v) 0 ^ 2 ≤
      max (p - u) 0 ^ 2 - max (q - u) 0 ^ 2 := by
  rw [sq_sub_sq, sq_sub_sq]
  have h (x : ℝ) : max (x - v) 0 ≤ max (x - u) 0 :=
    max_le_max (sub_le_sub_left huv x) le_rfl
  refine mul_le_mul (add_le_add (h p) (h q)) ?_
    (sub_nonneg.mpr (max_le_max (sub_le_sub_right hpq v) le_rfl))
    (add_nonneg (le_max_right ..) (le_max_right ..))
  rcases le_total u q with hq | hq
  · rw [max_eq_left (sub_nonneg.mpr (hq.trans hpq)), max_eq_left (sub_nonneg.mpr hq)]
    exact (max_sub_max_le_max ..).trans (max_le (by linarith) (by linarith))
  · rw [max_eq_right (sub_nonpos.mpr hq), max_eq_right (sub_nonpos.mpr (hq.trans huv))]
    exact sub_le_sub (h p) le_rfl

private theorem hinge_split (p u : ℝ) :
    max (p - u) 0 ^ 2 + max (u - p) 0 ^ 2 = (p - u) ^ 2 := by
  rcases le_total p u with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

/-- Apply monotonicity also to the complementary square to bound the reverse increment. -/
private theorem hinge_increment {p q u v d : ℝ}
    (hpq : q ≤ p) (hp : p - q ≤ d) (hv : v - u ≤ d) :
    max (p - u) 0 ^ 2 - max (q - u) 0 ^ 2 ≤
      max (p - v) 0 ^ 2 - max (q - v) 0 ^ 2 + 2 * d ^ 2 := by
  rcases le_total v u with h | h
  · exact (hinge_antitone hpq h).trans (le_add_of_nonneg_right (by positivity))
  have hc := hinge_antitone (neg_le_neg hpq) (neg_le_neg h)
  simp only [neg_sub_neg] at hc
  have hs := mul_le_mul hp hv (sub_nonneg.mpr h) ((sub_nonneg.mpr hpq).trans hp)
  linarith only [hc, hs, hinge_split p u, hinge_split q u, hinge_split p v, hinge_split q v]

private theorem hinge_pair {p q u v d W Z : ℝ}
    (hpq : q ≤ p) (hp : p - q ≤ d) (hv : v - u ≤ d) (hW : 0 ≤ W) (hZ : W ≤ Z) :
    W * max (p - u) 0 ^ 2 + Z * max (q - v) 0 ^ 2 ≤
      W * max (q - u) 0 ^ 2 + Z * max (p - v) 0 ^ 2 + (W + Z) * d ^ 2 := by
  have hd := mul_le_mul_of_nonneg_left (hinge_increment hpq hp hv) hW
  have hs := pow_le_pow_left₀ (le_max_right (q - v) 0)
    (max_le_max (sub_le_sub_right hpq v) le_rfl) 2
  have hz := mul_nonneg (sub_nonneg.mpr hZ) (add_nonneg (sub_nonneg.mpr hs) (sq_nonneg d))
  linarith only [hd, hz]

variable {n : ℕ} {r t a : ℝ} {e x y : Space n}
variable {K : ℝ≥0} {L : ℝ → ℝ} {w u : Space n → ℝ}

private theorem reflected_radii (hxy : ‖x‖ = ‖y‖) (hh : ⟪y, e⟫_ℝ = -⟪x, e⟫_ℝ)
    (r a : ℝ) :
    ‖(r + a / 2) • e + x - r • e‖ = ‖(r + a / 2) • e + y - (r + a) • e‖ := by
  rw [show (r + a / 2) • e + x - r • e = x + (a / 2) • e by module,
    show (r + a / 2) • e + y - (r + a) • e = y - (a / 2) • e by module]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right, hh, hxy]
  ring

/-- Translating equal-radius vectors along the axis preserves their order in norm. -/
theorem shifted_norm_le (hxy : ‖x‖ = ‖y‖) (hh : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ)
    {c : ℝ} (hc : 0 ≤ c) : ‖c • e + y‖ ≤ ‖c • e + x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm y e, real_inner_comm x e, hxy]
  linarith only [mul_le_mul_of_nonneg_left hh hc]

/-- Shifting the lower point back by `a` puts it on the same sphere about the old center. -/
private theorem shifted_test_le (ho : Ordered r t e u) (ht : -t ≤ r)
    (he : ‖e‖ = 1) (ha : 0 ≤ a) (hu : LipschitzWith K u)
    (hxy : ‖x - r • e‖ = ‖y - (r + a) • e‖) (hh : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ) :
    u y - u x ≤ K * a := by
  have h : u (y - a • e) ≤ u x := by
    apply ho r ⟨ht, le_rfl⟩
    · rw [show y - a • e - r • e = y - (r + a) • e by module]
      exact hxy
    · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      linarith only [hh, ha]
  have hl := hu.norm_sub_le y (y - a • e)
  rw [Real.norm_eq_abs, sub_sub_cancel, norm_smul, he, mul_one, Real.norm_of_nonneg ha] at hl
  exact (sub_le_sub_left h _).trans ((le_abs_self _).trans hl)

private theorem shifted_profile_le (he : ‖e‖ = 1) (ha : 0 ≤ a) (hl : LipschitzWith K L)
    (r : ℝ) (x : Space n) : L ‖x - (r + a) • e‖ - L ‖x - r • e‖ ≤ K * a := by
  have h := hl.dist_le_mul ‖x - (r + a) • e‖ ‖x - r • e‖
  rw [Real.dist_eq, Real.dist_eq] at h
  refine (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg))
  apply (abs_norm_sub_norm_le ..).trans
  rw [show x - (r + a) • e - (x - r • e) = -(a • e) by module, norm_neg, norm_smul, he,
    mul_one, Real.norm_of_nonneg ha]

private theorem lower_move_pair (ho : Ordered r t e u) (ht : -t ≤ r)
    (he : ‖e‖ = 1) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hL : Antitone L) (hl : LipschitzWith K L) (hu : LipschitzWith K u)
    (hw : ∀ z, 0 ≤ w z) (hm : ∀ z z', ‖z‖ ≤ ‖z'‖ → w z' ≤ w z)
    (hxy : ‖x‖ = ‖y‖) (hh : ⟪y, e⟫_ℝ = -⟪x, e⟫_ℝ) (hz : 0 ≤ ⟪x, e⟫_ℝ) :
    let F := fun (b : ℝ) z => w z * max (L ‖z - b • e‖ - u z) 0 ^ 2
    let X := (r + a / 2) • e + x
    let Y := (r + a / 2) • e + y
    F (r + a) X + F (r + a) Y ≤ F r X + F r Y + (w X + w Y) * ((K : ℝ) * a) ^ 2 := by
  have hx := reflected_radii hxy hh r a
  have hy := reflected_radii hxy.symm (by rw [hh, neg_neg]) r a
  have hyx : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ := by rw [hh]; exact neg_le_self hz
  have hL' : L ‖(r + a / 2) • e + x - r • e‖ ≤ L ‖(r + a / 2) • e + x - (r + a) • e‖ := by
    apply hL
    rw [← hy, show (r + a / 2) • e + y - r • e = (a / 2) • e + y by module,
      show (r + a / 2) • e + x - r • e = (a / 2) • e + x by module]
    exact shifted_norm_le hxy hyx (by positivity)
  have hu' := shifted_test_le ho ht he ha hu hx (by
    rw [inner_add_left, inner_add_left]
    exact add_le_add le_rfl hyx)
  have hw' := hm _ _ (shifted_norm_le hxy hyx (show 0 ≤ r + a / 2 by positivity))
  dsimp only
  rw [← hx, hy]
  exact hinge_pair hL' (shifted_profile_le he ha hl r _) hu' (hw _) hw'

private theorem lower_move_reflection (ho : Ordered r t e u) (ht : -t ≤ r)
    (he : ‖e‖ = 1) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hL : Antitone L) (hl : LipschitzWith K L) (hu : LipschitzWith K u)
    (hw : ∀ z, 0 ≤ w z) (hm : ∀ z z', ‖z‖ ≤ ‖z'‖ → w z' ≤ w z) (x : Space n) :
    let F := fun (b : ℝ) z => w z * max (L ‖z - b • e‖ - u z) 0 ^ 2
    let X := (r + a / 2) • e + x
    let Y := (r + a / 2) • e + (ℝ ∙ e)ᗮ.reflection x
    F (r + a) X + F (r + a) Y ≤ F r X + F r Y + (w X + w Y) * ((K : ℝ) * a) ^ 2 := by
  let R := (ℝ ∙ e)ᗮ.reflection
  have hh : ⟪R x, e⟫_ℝ = -⟪x, e⟫_ℝ := by
    have h := R.inner_map_map x e
    rw [show R e = -e from Submodule.reflection_orthogonalComplement_singleton_eq_neg e,
      inner_neg_right] at h
    exact neg_eq_iff_eq_neg.mp h
  rcases le_total 0 ⟪x, e⟫_ℝ with hz | hz
  · exact lower_move_pair ho ht he ha hr hL hl hu hw hm (R.norm_map x).symm hh hz
  · have ht' : 0 ≤ ⟪R x, e⟫_ℝ := by rw [hh]; exact neg_nonneg.mpr hz
    have hp := lower_move_pair ho ht he ha hr hL hl hu hw hm (R.norm_map x)
      (by rw [hh, neg_neg]) ht'
    dsimp only [R] at hp ⊢
    linarith only [hp]

/-- Moving a nonincreasing radial lower obstacle from `r • e` to `(r + a) • e` at a fixed
ordered test function increases the integrated squared violation by at most quadratic order.
The radial weight may vanish outside a ball. -/
theorem Ordered.lower_move (ho : Ordered r t e u) (ht : -t ≤ r)
    (he : ‖e‖ = 1) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hL : Antitone L) (hl : LipschitzWith K L) (hu : LipschitzWith K u)
    (hw : ∀ z, 0 ≤ w z) (hm : ∀ z z', ‖z‖ ≤ ‖z'‖ → w z' ≤ w z) (hi : Integrable w)
    (h₀ : Integrable fun z => w z * max (L ‖z - r • e‖ - u z) 0 ^ 2)
    (h₁ : Integrable fun z => w z * max (L ‖z - (r + a) • e‖ - u z) 0 ^ 2) :
    (∫ z, w z * max (L ‖z - (r + a) • e‖ - u z) 0 ^ 2) ≤
      (∫ z, w z * max (L ‖z - r • e‖ - u z) 0 ^ 2) + (K : ℝ) ^ 2 * a ^ 2 * ∫ z, w z := by
  let R := (ℝ ∙ e)ᗮ.reflection
  let p := (r + a / 2) • e
  let d := ((K : ℝ) * a) ^ 2
  obtain ⟨hj₀, he₀⟩ := double_integral R p _ h₀
  obtain ⟨hj₁, he₁⟩ := double_integral R p _ h₁
  obtain ⟨hj, he'⟩ := double_integral R p _ hi
  have h := integral_mono hj₁ (hj₀.add (hj.mul_const d))
    (fun x => lower_move_reflection ho ht he ha hr hL hl hu hw hm x)
  simp only [Pi.add_apply] at h
  rw [integral_add hj₀ (hj.mul_const d), integral_mul_const, he₁, he₀, he'] at h
  unfold d at h
  linarith only [h]

end Weighted
