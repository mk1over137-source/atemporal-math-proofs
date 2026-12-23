-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBase

@[expose] public section

/-! # Convex combinations of radial projections

The single-ball estimates and the change of center adapt Mohan Kolli's
`lieb-oxford-neumann/global/heat/HeatOrder.lean`. For a finite combination,
we compare the terms of the squared norm in pairs. This implements the
variance argument without ordering the index set or dividing by any weight.
-/

noncomputable section

namespace Weighted

open Set
open scoped InnerProductSpace

variable {n : ℕ} {B : ℝ} {x y p : Space n}

/-- Radial projection onto the closed ball of radius `B ≥ 0` about the origin. -/
def ballProj (B : ℝ) (x : Space n) : Space n :=
  if ‖x‖ ≤ B then x else (B / ‖x‖) • x

/-- Projection truncates the radius. -/
theorem norm_ballProj (hB : 0 ≤ B) (x : Space n) :
    ‖ballProj B x‖ = min ‖x‖ B := by
  rcases le_or_gt ‖x‖ B with hx | hx
  · rw [ballProj, ite_eq_left hx, min_eq_left hx]
  have h := hB.trans_lt hx
  rw [ballProj, ite_eq_right hx.not_ge, min_eq_right hx.le, norm_smul,
    Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h.ne']

private theorem proj_variation (hp : ‖p‖ ≤ B) (x : Space n) :
    ⟪x - ballProj B x, p - ballProj B x⟫_ℝ ≤ 0 := by
  rcases le_or_gt ‖x‖ B with hx | hx
  · simp [ballProj, hx]
  have h := ((norm_nonneg _).trans hp).trans_lt hx
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm x p)
  have h1 : ⟪x, p⟫_ℝ ≤ ‖x‖ * B := hi.trans (mul_le_mul_of_nonneg_left hp h.le)
  have ha : B / ‖x‖ ≤ 1 := (div_le_one h).mpr hx.le
  rw [ballProj, ite_eq_right hx.not_ge, show x - (B / ‖x‖) • x = (1 - B / ‖x‖) • x by
    rw [sub_smul, one_smul], real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ h.ne', mul_comm B]
  exact sub_nonpos.mpr h1

/-- Projection onto a ball is nonexpansive, also at radius zero. -/
theorem ballProj_lipschitz (hB : 0 ≤ B) : LipschitzWith 1 (ballProj (n := n) B) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hb (z : Space n) : ‖ballProj B z‖ ≤ B := by
    rw [norm_ballProj hB]
    exact min_le_right _ _
  have hx := proj_variation (hb y) x
  have hy := proj_variation (hb x) y
  let d := ballProj B x - ballProj B y
  rw [← neg_sub (ballProj B x) (ballProj B y), inner_neg_right] at hx
  have hl : ‖d‖ ^ 2 ≤ ⟪x - y, d⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    change -⟪x - ballProj B x, d⟫_ℝ ≤ 0 at hx
    change ⟪y - ballProj B y, d⟫_ℝ ≤ 0 at hy
    rw [inner_sub_left] at hx hy
    rw [inner_sub_left]
    linarith only [hx, hy]
  have hh := hl.trans ((le_abs_self _).trans (abs_real_inner_le_norm (x - y) d))
  change ‖d‖ ≤ ‖x - y‖
  nlinarith only [hh, norm_nonneg d, norm_nonneg (x - y)]

private theorem proj_center (hp : ‖p‖ ≤ B) (hd : ‖y‖ ≤ ‖x‖)
    (hh : ‖x - p‖ = ‖y - p‖) : ‖ballProj B x - p‖ ≤ ‖ballProj B y - p‖ := by
  have hB := (norm_nonneg _).trans hp
  rcases le_or_gt ‖y‖ B with hy | hy
  · have h := (ballProj_lipschitz hB).dist_le_mul x p
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show ballProj B p = p by rw [ballProj, ite_eq_left hp], hh] at h
    rwa [show ballProj B y = y by rw [ballProj, ite_eq_left hy]]
  have hx := hy.trans_le hd
  have h0 := hB.trans_lt hy
  have h1 := h0.trans_le hd
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm y p)
  have hj : ⟪y, p⟫_ℝ ≤ ‖y‖ * ‖y‖ :=
    hi.trans (mul_le_mul_of_nonneg_left (hp.trans hy.le) h0.le)
  have hk : 0 ≤ ‖y‖ * (‖x‖ + ‖y‖) - 2 * ⟪y, p⟫_ℝ := by
    linarith only [hj, mul_le_mul_of_nonneg_left hd h0.le]
  have hs := congrArg (fun a : ℝ => a ^ 2) hh
  rw [norm_sub_sq_real, norm_sub_sq_real] at hs
  have hv : ⟪y, p⟫_ℝ / ‖y‖ ≤ ⟪x, p⟫_ℝ / ‖x‖ := by
    rw [div_le_div_iff₀ h0 h1]
    linarith only [mul_nonneg (sub_nonneg.mpr hd) hk, congrArg (fun a : ℝ => ‖y‖ * a) hs]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_ballProj hB, norm_ballProj hB,
    min_eq_right hx.le, min_eq_right hy.le, ballProj, ballProj, ite_eq_right hx.not_ge,
    ite_eq_right hy.not_ge, real_inner_smul_left, real_inner_smul_left,
    div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hv hB]

variable {ι : Type*} {R : ι → ℝ}

/-- The identity at `none` and a radial projection at each `some i`. -/
def component (R : ι → ℝ) (i : Option ι) (x : Space n) : Space n :=
  match i with
  | none => x
  | some j => ballProj (R j) x

private theorem component_scalar (hR : ∀ i, 0 ≤ R i) (i : Option ι) (d : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x : Space n, ‖x‖ = d → component R i x = a • x := by
  cases i with
  | none => exact ⟨1, zero_le_one, fun x _ => (one_smul ℝ x).symm⟩
  | some j =>
    rcases le_or_gt d (R j) with hd | hd
    · exact ⟨1, zero_le_one, fun x hx => by simp [component, ballProj, hx, hd]⟩
    refine ⟨R j / d, div_nonneg (hR j) ((hR j).trans hd.le), fun x hx => ?_⟩
    simp [component, ballProj, hx, hd.not_ge]

private theorem component_gap (hR : ∀ i, 0 ≤ R i) (i j : Option ι) (x : Space n) :
    ‖component R i x - component R j x‖ = |‖component R i x‖ - ‖component R j x‖| := by
  obtain ⟨a, ha, hi⟩ := component_scalar (n := n) hR i ‖x‖
  obtain ⟨d, hd, hj⟩ := component_scalar (n := n) hR j ‖x‖
  rw [hi x rfl, hj x rfl, ← sub_smul, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hd, Real.norm_eq_abs,
    ← sub_mul, abs_mul, abs_norm]

private theorem gap_mono (hR : ∀ i, 0 ≤ R i) (i j : Option ι) (hd : ‖y‖ ≤ ‖x‖) :
    ‖component R i y - component R j y‖ ≤ ‖component R i x - component R j x‖ := by
  rw [component_gap hR, component_gap hR]
  cases i <;> cases j <;> simp only [component, norm_ballProj (hR _)] <;> grind

private theorem component_center_inner (hp : ∀ i, ‖p‖ ≤ R i)
    (hd : ‖y‖ ≤ ‖x‖) (hh : ‖x - p‖ = ‖y - p‖) (i j : Option ι) :
    ⟪component R i x - p, component R j x - p⟫_ℝ ≤
      ⟪component R i y - p, component R j y - p⟫_ℝ := by
  have h (k : Option ι) : ‖component R k x - p‖ ^ 2 ≤ ‖component R k y - p‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    cases k with
    | none => exact hh.le
    | some l => exact proj_center (hp l) hd hh
  have hg := gap_mono (fun l => (norm_nonneg _).trans (hp l)) i j hd
  have hgap := pow_le_pow_left₀ (norm_nonneg _) hg 2
  have he (z : Space n) := norm_sub_sq_real (component R i z - p) (component R j z - p)
  simp only [sub_sub_sub_cancel_right] at he
  linarith only [h i, h j, he x, he y, hgap]

variable [Fintype ι] {w : Option ι → ℝ}

/-- A weighted sum of radial projections, including an identity term. -/
def blend (w : Option ι → ℝ) (R : ι → ℝ) (x : Space n) : Space n :=
  ∑ i, w i • component R i x

/-- Convex combinations of the projections are nonexpansive. -/
theorem blend_lipschitz (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hR : ∀ i, 0 ≤ R i) :
    LipschitzWith 1 (blend (n := n) w R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, blend, blend,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw i)]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      cases i with
      | none => exact le_rfl
      | some j =>
        simpa only [component, NNReal.coe_one, one_mul, dist_eq_norm] using
          (ballProj_lipschitz (hR j)).dist_le_mul x y
    _ = ‖x - y‖ := by rw [← Finset.sum_mul, hs, one_mul]

private theorem norm_blend (hw : ∀ i, 0 ≤ w i) (hR : ∀ i, 0 ≤ R i) (x : Space n) :
    ‖blend w R x‖ = ∑ i, w i * ‖component R i x‖ := by
  choose a ha hp using fun i => component_scalar (n := n) hR i ‖x‖
  have he (i) := hp i x rfl
  have hw' : 0 ≤ ∑ i, w i * a i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i)
  simp only [blend, he, smul_smul, ← Finset.sum_smul, norm_smul,
    Real.norm_of_nonneg hw', Real.norm_of_nonneg (ha _), Finset.sum_mul, mul_assoc]

private theorem blend_norm_mono (hw : ∀ i, 0 ≤ w i) (hR : ∀ i, 0 ≤ R i)
    (hd : ‖y‖ ≤ ‖x‖) : ‖blend w R y‖ ≤ ‖blend w R x‖ := by
  rw [norm_blend hw hR, norm_blend hw hR]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  cases i with
  | none => exact hd
  | some j =>
    simp only [component, norm_ballProj (hR j)]
    exact min_le_min hd le_rfl

private theorem blend_center (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ i, ‖p‖ ≤ R i) (hd : ‖y‖ ≤ ‖x‖) (hh : ‖x - p‖ = ‖y - p‖) :
    ‖blend w R x - p‖ ≤ ‖blend w R y - p‖ := by
  have he (z : Space n) : blend w R z - p = ∑ i, w i • (component R i z - p) := by
    simp only [blend, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [he, he, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (component_center_inner hp hd hh j i) (hw j)) (hw i)

variable {c b r t : ℝ} {e : Space n}

private theorem sphere_shift (c : ℝ) (e x y : Space n) :
    ‖x - c • e‖ ^ 2 - ‖y - c • e‖ ^ 2 =
      (‖x‖ ^ 2 - ‖y‖ ^ 2) - 2 * c * (⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right]
  ring

private theorem blend_pair_pos (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hc : 0 < c) (hp : ∀ i, ‖c • e‖ ≤ R i)
    (hh : ‖x - c • e‖ = ‖y - c • e‖) (hz : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ) :
    ∃ d ∈ Icc (0 : ℝ) c, ‖blend w R x - d • e‖ = ‖blend w R y - d • e‖ ∧
      ⟪blend w R y, e⟫_ℝ ≤ ⟪blend w R x, e⟫_ℝ := by
  have hd : ‖y‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := sphere_shift c e x y
    rw [hh, sub_self] at h
    linarith only [h, mul_nonneg hc.le (sub_nonneg.mpr hz)]
  have ha := blend_norm_mono hw (fun i => (norm_nonneg _).trans (hp i)) hd
  have hb := blend_center hw hs hp hd hh
  let F := fun a : ℝ => ‖blend w R x - a • e‖ - ‖blend w R y - a • e‖
  have hF : ContinuousOn F (Icc (0 : ℝ) c) := by unfold F; fun_prop
  have h0 : (0 : ℝ) ∈ Icc (F c) (F 0) := by
    refine ⟨sub_nonpos.mpr hb, ?_⟩
    simpa [F] using (sub_nonneg.mpr ha)
  obtain ⟨d, hc', hd'⟩ := intermediate_value_Icc' hc.le hF h0
  refine ⟨d, hc', sub_eq_zero.mp hd', ?_⟩
  have hv := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hw' := pow_le_pow_left₀ (norm_nonneg _) ha 2
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * c by positivity)
  linarith only [hv, hw', sphere_shift c e (blend w R x) (blend w R y)]

private theorem blend_pair_zero (hw : ∀ i, 0 ≤ w i) (hR : ∀ i, 0 ≤ R i)
    (hh : ‖x‖ = ‖y‖) (hz : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ) :
    ‖blend w R x‖ = ‖blend w R y‖ ∧ ⟪blend w R y, e⟫_ℝ ≤ ⟪blend w R x, e⟫_ℝ := by
  constructor
  · exact le_antisymm (blend_norm_mono hw hR hh.le) (blend_norm_mono hw hR hh.ge)
  · rw [blend, blend, sum_inner, sum_inner]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨a, ha, hi⟩ := component_scalar (n := n) hR i ‖y‖
    simp only [hi y rfl, hi x hh, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz ha) (hw i)

/-- Lemma 3. Composition with a convex combination of projections preserves the
axial order provided all projection balls contain the segment of centers. -/
theorem Ordered.blend {u : Space n → ℝ} (hu : Ordered r t e u)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hR : ∀ i, b ≤ R i)
    (hr : r ∈ Icc (0 : ℝ) b) (ht : t ∈ Icc (0 : ℝ) b) (he : ‖e‖ = 1) :
    Ordered r t e (u ∘ Weighted.blend w R) := by
  intro c hc x y hh hz
  have hp (i) : ‖c • e‖ ≤ R i := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨(neg_le_neg ht.2).trans hc.1, hc.2.trans hr.2⟩).trans (hR i)
  rcases lt_trichotomy 0 c with h | h | h
  · obtain ⟨d, hd, ha, hb⟩ := blend_pair_pos hw hs h hp hh hz
    exact hu d ⟨(neg_nonpos.mpr ht.1).trans hd.1, hd.2.trans hc.2⟩ _ _ ha hb
  · subst c
    simp only [zero_smul, sub_zero] at hh
    obtain ⟨ha, hb⟩ := blend_pair_zero hw (fun i => (norm_nonneg _).trans (hp i)) hh hz
    exact hu 0 hc _ _ (by simpa only [zero_smul, sub_zero] using ha) hb
  · obtain ⟨d, hd, ha, hb⟩ := blend_pair_pos hw hs (neg_pos.mpr h)
      (e := -e) (x := y) (y := x) (R := R)
      (fun i => by simpa only [neg_smul, smul_neg, neg_neg] using hp i)
      (by simpa only [neg_smul, smul_neg, neg_neg] using hh.symm)
      (by simpa only [inner_neg_right, neg_le_neg_iff] using hz)
    apply hu (-d) ⟨by linarith only [hc.1, hd.2], by linarith only [hr.1, hd.1]⟩
    · simpa only [neg_smul, smul_neg] using ha.symm
    · simpa only [inner_neg_right, neg_le_neg_iff] using hb

end Weighted
