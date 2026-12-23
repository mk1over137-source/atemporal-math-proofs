-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSoftValue

@[expose] public section

/-! # A small slope at a nearly flat portion of the soft value -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {n : ℕ} {P : Profiles} {u : Space n → ℝ} {l : ℝ}

private theorem hinge_center (hu : P.Good u) (x p y : Space n) :
    max (P.L ‖x - p‖ - u x) 0 ^ 2 - max (P.L ‖x - y‖ - u x) 0 ^ 2 ≤
      2 * P.s * P.K * dist p y := by
  have hb (z : Space n) : max (P.L ‖x - z‖ - u x) 0 ≤ P.s :=
    max_le ((sub_le_self _ (hu.2 x).1).trans (P.bL _).2) ((hu.2 x).1.trans (hu.2 x).2)
  have hf : LipschitzWith P.K (fun z => P.L ‖x - z‖) := by
    simpa only [Function.comp_def, dist_eq_norm, mul_one] using
      P.hL.comp (LipschitzWith.dist_right x)
  have h := hf.le_add_mul p y
  have hd : max (P.L ‖x - p‖ - u x) 0 - max (P.L ‖x - y‖ - u x) 0 ≤ P.K * dist p y :=
    (max_sub_max_le_max ..).trans (max_le (by linarith only [h]) (by rw [sub_self]; positivity))
  rw [sq_sub_sq, mul_assoc (2 * P.s), two_mul]
  exact (mul_le_mul_of_nonneg_left hd (add_nonneg (le_max_right ..) (le_max_right ..))).trans
    (mul_le_mul_of_nonneg_right (add_le_add (hb p) (hb y)) (by positivity))

private theorem loss_center (D : Domain n) (hu : P.Good u) (p y : Space n) :
    loss D.w P.L p u - loss D.w P.L y u ≤
      (2 * P.s * P.K * dist p y) * ∫ x, D.w x := by
  have hi := loss_integrable D.int D.off P.hL.continuous hu.1.continuous
  unfold loss
  rw [← integral_sub (hi p) (hi y), ← integral_const_mul]
  refine integral_mono ((hi p).sub (hi y)) (D.int.const_mul _) ?_
  intro x
  simpa only [mul_sub, sub_mul, mul_comm (D.w x)] using
    mul_le_mul_of_nonneg_left (hinge_center hu x p y) (D.nn x)

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b : ℝ}

/-- A common bound for the trial functions gives continuity in the first center.
No continuous choice of minimizers is required. -/
theorem Shells.soft_continuous (P : Profiles) (q : Space n) (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) (hl : 0 < l) :
    Continuous (fun p => softValue (S.domain B n) P l p q) := by
  let D := S.domain B n
  refine (LipschitzWith.of_le_add_mul' (l * (2 * P.s * P.K) * ∫ x, D.w x) ?_).continuous
  intro p y
  obtain ⟨u, hu, _, _, he⟩ := S.soft_eq P y q hB hb hR hl
  refine (softValue_le hl hu D p q).trans ?_
  rw [← he]
  unfold cost penalty
  have h := mul_le_mul_of_nonneg_left (loss_center D hu p y) hl.le
  change energy D.w u + l * (loss D.w P.L p u + _) ≤ energy D.w u + l *
    (loss D.w P.L y u + _) + _
  linarith only [h]

private theorem slope_at_minimum {f : ℝ → ℝ} {z k a d r : ℝ} (hk : 0 < k)
    (hr : r ∈ Icc a d) (hrd : r < d) (hm : IsMinOn (fun x => f x / k + x) (Icc a d) r)
    (hz : HasDerivAt f z r) : -k ≤ z := by
  have ht := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc a d).segment_subset hr (right_mem_Icc.mpr (hr.1.trans hr.2)))
  have hd := ((hz.div_const k).add (hasDerivAt_id' r)).hasFDerivAt.hasFDerivWithinAt
    (s := Icc a d)
  have h := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd ht
  change 0 ≤ (d - r) * (z / k + 1) at h
  have hz' := nonneg_of_mul_nonneg_right h (sub_pos.mpr hrd)
  have hq : -1 ≤ z / k := by linarith only [hz']
  simpa using (le_div_iff₀ hk).mp hq

/-- If the soft value drops by less than the prescribed budget, freeze the
ordered Neumann solution at a minimizer after adding the linear tilt. Its
one-sided comparison bounds any derivative of the fixed trial's cost there. -/
theorem Shells.soft_witness (P : Profiles) {e : Space n} {a d t : ℝ}
    (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b) (ha : 0 ≤ a) (hab : a < d) (hd : d ≤ b)
    (hl : 0 < l) {k : ℝ} (hk : 0 < k)
    (hdrop : softValue (S.domain B n) P l (a • e) ((-t) • e) <
      softValue (S.domain B n) P l (d • e) ((-t) • e) + k * (d - a)) :
    let D := S.domain B n
    let q := (-t) • e
    ∃ r ∈ Icc a d, ∃ u, P.Good u ∧ Ordered r t e u ∧ NeumannEquation D P l (r • e) q u ∧
      cost P D.w l (r • e) q u = softValue D P l (r • e) q ∧
      ∀ z, HasDerivAt (fun x : ℝ => cost P D.w l (x • e) q u) z r → -k ≤ z := by
  let D := S.domain B n
  let q := (-t) • e
  let F := fun x : ℝ => softValue D P l (x • e) q
  have hc : Continuous F :=
    (S.soft_continuous P q hB hb hR hl).comp (continuous_id.smul continuous_const)
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    ((hc.div_const k).add continuous_id).continuousOn
  have hrd : r < d := by
    refine hr.2.lt_of_ne ?_
    rintro rfl
    have h₁ : F r / k + r ≤ F a / k + a := hm (left_mem_Icc.mpr hab.le)
    have h₂ : (F a - F r) / k < r - a :=
      (div_lt_iff₀ hk).mpr (by rw [mul_comm]; exact sub_lt_iff_lt_add'.mpr hdrop)
    rw [sub_div] at h₂
    linarith only [h₁, h₂]
  obtain ⟨u, hu, ho, hn, hu'⟩ := S.soft_eq P (r • e) q hB hb hR hl
  have hr' : r ∈ Icc 0 b := ⟨ha.trans hr.1, hr.2.trans hd⟩
  refine ⟨r, hr, u, hu, ho r t e he hr' ht rfl rfl, hn, hu', fun z hz => ?_⟩
  refine slope_at_minimum hk hr hrd ?_ hz
  intro x hx
  change cost P D.w l (r • e) q u / k + r ≤ cost P D.w l (x • e) q u / k + x
  rw [hu']
  exact (hm hx).trans (add_le_add_left
    (div_le_div_of_nonneg_right (softValue_le hl hu D (x • e) q) hk.le) x)

end Weighted
