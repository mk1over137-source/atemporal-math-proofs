-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSlopeBase
public import WeightedDipole

@[expose] public section

/-! # Comparing the displacement derivative with the dipole test -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {s α β r t ε δ l : ℝ} {e p x : Space n} {D : Domain n}
  {P : Profiles} {u : Space n → ℝ}

private theorem slope_factor {d z a : ℝ} (hn : 1 ≤ n)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (ha : ε ≤ a) (hd : 0 < d) (hz : 0 ≤ z) :
    ε * δ ^ (n - 1) * (z / max δ d ^ n) ≤ a * (z / d) := by
  have hpow : δ ^ (n - 1) * d ≤ max δ d ^ n := by
    have h := mul_le_mul (pow_le_pow_left₀ hδ.le (le_max_left δ d) (n - 1))
      (le_max_right δ d) hd.le (by positivity)
    rwa [← pow_succ, Nat.sub_add_cancel hn] at h
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hd]
  calc
    _ = ε * (δ ^ (n - 1) * d) * z := by ring
    _ ≤ a * max δ d ^ n * z := mul_le_mul_of_nonneg_right
      (mul_le_mul ha hpow (by positivity) (hε.trans ha)) hz
    _ = _ := by ring

private theorem tilt_pair {y : Space n} (ho : Ordered r t e u) (D : Domain n)
    (P : Profiles) (α : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (hn : 1 ≤ n)
    (hr : 0 ≤ r) (ht : -t ≤ r) (hxy : ‖x‖ = ‖y‖) (he : ⟪y, e⟫_ℝ = -⟪x, e⟫_ℝ)
    (hz : 0 ≤ ⟪x, e⟫_ℝ) :
    let p := r • e
    let W := fun z => D.w z * max (P.L ‖z - p‖ - u z) 0
    let F := fun z => W z * tiltRate α ε p e z
    let G := fun z => W z * dipole δ p e z
    F (p+x) + F (p+y) ≤ ε * δ ^ (n - 1) * (G (p+x) + G (p+y)) := by
  let p := r • e
  have hyx : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ := he.le.trans (neg_le_self hz)
  have hu : u (p+y) ≤ u (p+x) := ho r ⟨ht, le_rfl⟩ _ _
    (by rw [add_sub_cancel_left, add_sub_cancel_left, hxy])
    (by rw [inner_add_left, inner_add_left]; exact add_le_add le_rfl hyx)
  have hw := D.anti _ _ (shifted_norm_le hxy hyx hr)
  let W := fun z => D.w z * max (P.L ‖x‖ - u z) 0
  have hW : W (p+x) ≤ W (p+y) := mul_le_mul hw
    (max_le_max (sub_le_sub_left hu _) le_rfl) (le_max_right ..) (D.nn _)
  dsimp only [tiltRate, dipole]
  simp only [add_sub_cancel_left, ← hxy, he, neg_div, mul_neg, ← sub_eq_add_neg,
    ← sub_mul]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have hf := slope_factor hn hδ hε.1
    (show ε ≤ if ‖x‖ < α then ε else 1 by split <;> first | exact le_rfl | exact hε.2)
    (norm_pos_iff.mpr hx) hz
  exact (mul_le_mul_of_nonpos_left hf (sub_nonpos.mpr hW)).trans_eq (by ring)

private theorem tilt_pair_integral (ho : Ordered r t e u) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hδ : 0 < δ) (hn : 1 ≤ n) (hr : 0 ≤ r) (ht : -t ≤ r) (hu : P.Good u)
    (hi : Integrable (fun x => D.w x * max (P.L ‖x - r • e‖ - u x) 0 *
      tiltRate α ε (r • e) e x)) :
    let W := fun x => D.w x * max (P.L ‖x - r • e‖ - u x) 0
    (∫ x, W x * tiltRate α ε (r • e) e x) ≤ ε * δ ^ (n - 1) *
      ∫ x, W x * dipole δ (r • e) e x := by
  let p := r • e
  let R := (ℝ ∙ e)ᗮ.reflection
  let W := fun x => D.w x * max (P.L ‖x - p‖ - u x) 0
  let g := fun x => W x * dipole δ p e x
  have hg : Integrable g := by
    have h₁ := P.hL.continuous
    have h₂ := hu.1.continuous
    have hc : Continuous (dipole δ p e) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun _ => pow_ne_zero _
        (ne_of_gt (lt_of_lt_of_le hδ (le_max_left ..))))
    simp only [g, W, mul_assoc]
    exact weight_mul_continuous D.int D.off (by fun_prop)
  obtain ⟨h₁, e₁⟩ := double_integral R p _ hi
  obtain ⟨h₂, e₂⟩ := double_integral R p g hg
  have hm := integral_mono h₁ (h₂.const_mul (ε * δ ^ (n - 1))) (fun x => by
    have hh : ⟪R x, e⟫_ℝ = -⟪x, e⟫_ℝ := by
      unfold R
      rw [LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm,
        Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_right]
    rcases le_total 0 ⟪x, e⟫_ℝ with hz | hz
    · exact tilt_pair ho D P α hε hδ hn hr ht (R.norm_map x).symm hh hz
    have h := tilt_pair ho D P α hε hδ hn hr ht (R.norm_map x)
      (by rw [hh, neg_neg]) (show 0 ≤ ⟪R x, e⟫_ℝ by rw [hh]; exact neg_nonneg.mpr hz)
    simpa only [g, W, p, add_comm] using h)
  rw [integral_const_mul, e₁, e₂, mul_left_comm (ε * _) (2 : ℝ)] at hm
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- For an ordered competitor, the derivative of the full cost with respect
to the high center is bounded above by a regularized dipole moment. -/
theorem Ordered.tilt_slope (ho : Ordered r t e u) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (hε : ε ∈ Icc (0 : ℝ) 1) (hu : (tiltProfiles α β ε hα hs hε).Good u)
    (he : ‖e‖ = 1) (hr : 0 ≤ r) (ht : -t ≤ r) (hl : 0 ≤ l) (hδ : 0 < δ)
    (q : Space n) :
    let P := tiltProfiles α β ε hα hs hε
    ∃ a, HasDerivAt (fun b : ℝ => cost P D.w l (b • e) q u) a r ∧
      a ≤ 2 * l * ε * δ ^ (n - 1) *
        ∫ x, D.w x * max (P.L ‖x - r • e‖ - u x) 0 * dipole δ (r • e) e x := by
  let P := tiltProfiles α β ε hα hs hε
  have hn : 1 ≤ n := by
    by_contra! h
    have hn : n = 0 := by omega
    subst n
    have hz : e = 0 := Subsingleton.elim _ _
    simp [hz] at he
  obtain ⟨hi, hd⟩ := tilt_loss_deriv D r he hα hs hε hu
  have hc := tilt_pair_integral ho hε hδ hn hr ht hu hi
  refine ⟨_, ((hd.add_const (loss D.w (fun z => -P.U z) q (fun x => -u x))).const_mul l
    |>.const_add (energy D.w u)), ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc zero_le_two) hl).trans_eq
    (by dsimp only [P]; ring)

end Weighted
