-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedCapVariation

@[expose] public section

/-! # Radial tests for a weighted obstacle minimum -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {D : Domain n} {P : Profiles} {K : ℝ≥0}
  {u : Space n → ℝ} {p q : Space n}

variable {r : ℝ} {c x : Space n}

private def cap (c : Space n) (r : ℝ) (x : Space n) : ℝ :=
  r ^ 2 - min (dist x c) r ^ 2

private theorem cap_bounds (hr : 0 < r) (c x : Space n) :
    cap c r x ∈ Icc 0 (r ^ 2) :=
  ⟨sub_nonneg.mpr (pow_le_pow_left₀ (le_min dist_nonneg hr.le) (min_le_right _ _) 2),
    sub_le_self _ (sq_nonneg _)⟩

private theorem cap_zero (hx : x ∉ ball c r) : cap c r x = 0 := by
  rw [cap, min_eq_right (not_lt.mp (mt mem_ball.mpr hx)), sub_self]

private theorem cap_lip (hr : 0 < r) (c : Space n) :
    LipschitzWith ⟨2 * r, by positivity⟩ (cap c r) := by
  let f := fun x => min (dist x c) r
  have hf : LipschitzWith 1 f := (LipschitzWith.dist_left c).min_const r
  have hn (x : Space n) : f x ∈ Icc 0 r :=
    ⟨le_min dist_nonneg hr.le, min_le_right _ _⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (r ^ 2 - f x ^ 2) (r ^ 2 - f y ^ 2) ≤ 2 * r * dist x y
  rw [dist_sub_left, Real.dist_eq, sq_sub_sq, abs_mul]
  have h := hf.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  have hsum : |f x + f y| ≤ 2 * r := by
    rw [abs_of_nonneg (add_nonneg (hn x).1 (hn y).1), two_mul]
    exact add_le_add (hn x).2 (hn y).2
  exact mul_le_mul hsum h (abs_nonneg _) (by positivity)

private theorem cap_inner (hx : x ∈ ball c r) :
    fderiv ℝ (cap c r) x = InnerProductSpace.toDual ℝ (Space n) ((-2 : ℝ) • (x - c)) := by
  have he : cap c r =ᶠ[𝓝 x] fun y => r ^ 2 - ‖y - c‖ ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [cap, min_eq_left (mem_ball.mp hy).le, dist_eq_norm]
  have hd := ((HasFDerivAt.sub_const c (hasFDerivAt_id x)).norm_sq).const_sub (r ^ 2)
  simp only [id_eq] at hd
  rw [he.fderiv_eq, hd.fderiv]
  ext z
  simp [InnerProductSpace.toDual_apply_apply]

private theorem cap_outer (hx : r < dist x c) : fderiv ℝ (cap c r) x = 0 := by
  have he : cap c r =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
      (lt_mem_nhds hx)] with y hy
    exact cap_zero (mt mem_ball.mp (not_lt.mpr (le_of_lt hy)))
  rw [he.fderiv_eq, fderiv_const_apply]

private theorem cap_pair (D : Domain n) (u : Space n → ℝ) (hr : 0 < r) (c : Space n) :
    (∫ x, D.w x * pairGrad (fderiv ℝ u x) (fderiv ℝ (cap c r) x)) =
    -2 * ∫ x in ball c r, D.w x * fderiv ℝ u x (x - c) := by
  have hs : ∀ᵐ x : Space n, x ∉ sphere c r := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using volume.addHaar_sphere_of_ne_zero c hr.ne'
  rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [mem_sphere] at hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [indicator_of_mem (mem_ball.mpr h), cap_inner (mem_ball.mpr h), pairGrad,
      LinearIsometryEquiv.symm_apply_apply, map_smul, smul_eq_mul]
    ring
  rw [indicator_of_notMem (mt mem_ball.mp h.not_gt), cap_outer h]
  simp [pairGrad]

/-- The admissible height of a compactly supported perturbation depends
only on a strictly positive slack at its center and on the radius. -/
private theorem cap_small {g : Space n → ℝ} (hg : Continuous g) (hc : 0 < g c) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ x : Space n, 0 ≤ g x → t * cap c r x ≤ g x := by
  obtain ⟨a, ha, hca⟩ := exists_between hc
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg) c
    (show c ∈ {x | a < g x} from hca)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have ht := div_pos ha (pow_pos hr.1 2)
  filter_upwards [Ioo_mem_nhdsGT ht] with t ht'
  intro x hx
  by_cases h : x ∈ ball c r
  · have hx' : a < g x := hs (ball_subset_ball hr.2.le h)
    exact (mul_le_mul_of_nonneg_left (cap_bounds hr.1 c x).2 ht'.1.le).trans
      (((lt_div_iff₀ (pow_pos hr.1 2)).mp ht'.2).trans hx').le
  rw [cap_zero h, mul_zero]
  exact hx

/-- Below the upper obstacle, every sufficiently small upward cap is
admissible. Its first variation controls the outward radial moment. -/
theorem Minimizes.radial_upper (hm : Minimizes P D p q u (fderiv ℝ u))
    (hu : LipschitzWith K u) (h : u c < P.U ‖c - q‖) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ x in ball c r, D.w x * fderiv ℝ u x (x - c)) ≤ 0 := by
  have hg : Continuous (fun x => P.U ‖x - q‖ - u x) :=
    (P.hU.continuous.comp (continuous_id.sub continuous_const).norm).sub hu.continuous
  filter_upwards [cap_small hg (sub_pos.mpr h), self_mem_nhdsWithin] with r hr hr'
  change 0 < r at hr'
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, Feasible P D p q (u + t • cap c r) := by
    filter_upwards [hr, self_mem_nhdsWithin] with t ht ht'
    unfold Feasible
    filter_upwards [hm.2.1] with x hx
    intro hx'
    obtain ⟨hl, hh⟩ := hx hx'
    have hn := mul_nonneg (show 0 < t from ht').le (cap_bounds hr' c x).1
    have hv := ht x (sub_nonneg.mpr hh)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith only [hl, hn, hv]
  have he := hm.first_variation hu (cap_lip hr' c) hf
  rw [cap_pair D u hr' c] at he
  linarith only [he]

/-- Above the lower obstacle, the downward cap gives the reverse sign. -/
theorem Minimizes.radial_lower (hm : Minimizes P D p q u (fderiv ℝ u))
    (hu : LipschitzWith K u) (h : P.L ‖c - p‖ < u c) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 ≤ ∫ x in ball c r, D.w x * fderiv ℝ u x (x - c) := by
  have hg : Continuous (fun x => u x - P.L ‖x - p‖) :=
    hu.continuous.sub (P.hL.continuous.comp (continuous_id.sub continuous_const).norm)
  filter_upwards [cap_small hg (sub_pos.mpr h), self_mem_nhdsWithin] with r hr hr'
  change 0 < r at hr'
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, Feasible P D p q (u + t • (-cap c r)) := by
    filter_upwards [hr, self_mem_nhdsWithin] with t ht ht'
    unfold Feasible
    filter_upwards [hm.2.1] with x hx
    intro hx'
    obtain ⟨hl, hh⟩ := hx hx'
    have hn := mul_nonneg (show 0 < t from ht').le (cap_bounds hr' c x).1
    have hv := ht x (sub_nonneg.mpr hl)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    constructor <;> linarith only [hh, hn, hv]
  have he := hm.first_variation hu (cap_lip hr' c).neg hf
  have heq (x : Space n) :
      pairGrad (fderiv ℝ u x) (fderiv ℝ (-cap c r) x) =
      -pairGrad (fderiv ℝ u x) (fderiv ℝ (cap c r) x) := by
    simp [pairGrad, fderiv_neg]
  simp only [heq, mul_neg, integral_neg, cap_pair D u hr' c] at he
  linarith only [he]

end Weighted
