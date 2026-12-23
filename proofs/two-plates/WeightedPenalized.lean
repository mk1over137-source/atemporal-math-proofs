-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedValue

@[expose] public section

/-!
# Penalized selection against every Sobolev competitor

Approximate an arbitrary test in weighted L² while controlling the energy. The
positive part is nonexpansive, so both squared penalties pass to the limit.
Clipping the approximants decreases each penalty separately, even if the two
obstacles cross. The limiting test requires no range or feasibility hypothesis.
-/

noncomputable section
namespace Weighted

open Set Filter MeasureTheory
open scoped Topology NNReal

variable {n : ℕ} {D : Domain n} {P : Profiles} {p q : Space n}
variable {u v : Space n → ℝ} {l δ C : ℝ}

private theorem hinge_approx (hδ : 0 < δ) (a x y : ℝ) :
    max (a - x) 0 ^ 2 ≤ (1 + δ) * max (a - y) 0 ^ 2 + (1 + δ⁻¹) * (x - y) ^ 2 := by
  have h := derivative_square hδ (max (a - x) 0) (max (a - y) 0)
  simp only [Real.norm_eq_abs, sq_abs] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  apply sq_le_sq.mpr
  refine (abs_max_sub_max_le_max ..).trans ?_
  rw [sub_sub_sub_cancel_left, sub_self, abs_zero, abs_sub_comm y x]
  exact max_le le_rfl (abs_nonneg _)

/-- A weighted squared hinge is integrable as soon as a comparison hinge and
the weighted squared difference are integrable. -/
private theorem loss_error {L : ℝ → ℝ} (hL : Continuous L)
    (hu : AEStronglyMeasurable u volume)
    (hv : Integrable (fun x => D.w x * max (L ‖x - p‖ - v x) 0 ^ 2))
    (hi : Integrable (fun x => D.w x * (u x - v x) ^ 2)) (hδ : 0 < δ) :
    Integrable (fun x => D.w x * max (L ‖x - p‖ - u x) 0 ^ 2) ∧
      loss D.w L p u ≤ (1 + δ) * loss D.w L p v + (1 + δ⁻¹) * ∫ x, D.w x * (u x - v x) ^ 2 := by
  have ha := hv.const_mul (1 + δ)
  have hb := hi.const_mul (1 + δ⁻¹)
  have h (x) : D.w x * max (L ‖x - p‖ - u x) 0 ^ 2 ≤
      (1 + δ) * (D.w x * max (L ‖x - p‖ - v x) 0 ^ 2) +
      (1 + δ⁻¹) * (D.w x * (u x - v x) ^ 2) := by
    exact (mul_le_mul_of_nonneg_left
      (hinge_approx hδ (L ‖x - p‖) (u x) (v x)) (D.nn x)).trans_eq (by ring)
  have hc : Continuous (fun x => L ‖x - p‖) := by fun_prop
  have hm : AEMeasurable (fun x => max (L ‖x - p‖ - u x) 0 ^ 2) volume :=
    ((hc.aemeasurable.sub hu.aemeasurable).max aemeasurable_const).pow_const (2 : ℕ)
  have hj : Integrable (fun x => D.w x * max (L ‖x - p‖ - u x) 0 ^ 2) := by
    refine (ha.add hb).mono' (D.int.1.mul hm.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (D.nn x) (sq_nonneg _))]
    exact h x
  refine ⟨hj, ?_⟩
  unfold loss
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha hb]
  exact integral_mono hj (ha.add hb) h

private theorem loss_near (p : Space n) {L : ℝ → ℝ} (hL : Continuous L)
    (hu : AEStronglyMeasurable u volume) (hv : Continuous v)
    (hi : Integrable (fun x => D.w x * (v x - u x) ^ 2))
    (hh : (∫ x, D.w x * (v x - u x) ^ 2) ≤ δ ^ 2) (hδ : 0 < δ) :
    loss D.w L p v ≤ (1 + δ) * loss D.w L p u + (δ ^ 2 + δ) := by
  have hi' : Integrable (fun x => D.w x * (u x - v x) ^ 2) := by
    simpa only [sub_sq_comm (u _) (v _)] using hi
  have hj := (loss_error hL hu (loss_integrable D.int D.off hL hv p) hi' one_pos).1
  apply (loss_error hL hv.aestronglyMeasurable hj hi hδ).2.trans
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 + δ⁻¹)).trans_eq
    (by field_simp)

private theorem penalty_near (P : Profiles) (p q : Space n)
    (hu : AEStronglyMeasurable u volume) (hv : Continuous v)
    (hi : Integrable (fun x => D.w x * (v x - u x) ^ 2))
    (hh : (∫ x, D.w x * (v x - u x) ^ 2) ≤ δ ^ 2) (hδ : 0 < δ) :
    penalty P D.w p q v ≤ (1 + δ) * penalty P D.w p q u + 2 * (δ ^ 2 + δ) := by
  have he (x) : ((-v) x - (-u) x) ^ 2 = (v x - u x) ^ 2 := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, sub_sq_comm]
  have hL := loss_near p P.hL.continuous hu hv hi hh hδ
  have hU := loss_near q (D := D) P.hU.continuous.neg hu.neg hv.neg
    (by simpa only [he] using hi) (by simpa only [he] using hh) hδ
  unfold penalty
  rw [mul_add, two_mul, add_add_add_comm]
  exact add_le_add hL hU

private theorem clip_cost (D : Domain n) (P : Profiles) (p q : Space n)
    (hl : 0 ≤ l) {J : ℝ≥0} (hv : LipschitzWith J v) :
    ∃ g, LipschitzWith J g ∧ (∀ x, g x ∈ Icc 0 P.s) ∧
      cost P D.w l p q g ≤ cost P D.w l p q v := by
  let φ : ℝ → ℝ := fun z => max 0 (min P.s z)
  have hφ : LipschitzWith 1 φ := (LipschitzWith.id.const_min P.s).const_max 0
  have hg : LipschitzWith J (φ ∘ v) := by simpa using hφ.comp hv
  have hs := (P.bL 0).1.trans (P.bL 0).2
  refine ⟨φ ∘ v, hg, fun x => ⟨le_max_left .., max_le hs (min_le_left ..)⟩,
    add_le_add (energy_contract D.int D.nn hv hφ) (mul_le_mul_of_nonneg_left ?_ hl)⟩
  apply add_le_add
  · apply integral_mono (loss_integrable D.int D.off P.hL.continuous hg.continuous p)
      (loss_integrable D.int D.off P.hL.continuous hv.continuous p)
    intro x
    apply mul_le_mul_of_nonneg_left _ (D.nn x)
    apply pow_le_pow_left₀ (le_max_right ..)
    rcases le_total (v x) P.s with h | h
    · have hx : v x ≤ φ (v x) := by simpa only [φ, min_eq_right h] using le_max_right 0 (v x)
      exact max_le_max (sub_le_sub_left hx _) le_rfl
    · have hx : P.L ‖x - p‖ ≤ φ (v x) := by
        simpa only [φ, min_eq_left h, max_eq_right hs] using (P.bL ‖x - p‖).2
      exact max_le (le_trans (sub_nonpos.mpr hx) (le_max_right ..)) (le_max_right ..)
  · apply integral_mono (loss_integrable D.int D.off P.hU.continuous.neg hg.continuous.neg q)
      (loss_integrable D.int D.off P.hU.continuous.neg hv.continuous.neg q)
    intro x
    apply mul_le_mul_of_nonneg_left _ (D.nn x)
    apply pow_le_pow_left₀ (le_max_right ..)
    simp only [Pi.neg_apply, Function.comp_apply, neg_sub_neg]
    rcases le_total 0 (v x) with h | h
    · have hx : φ (v x) ≤ v x := max_le h (min_le_right ..)
      exact max_le_max (sub_le_sub_right hx _) le_rfl
    · have hx : φ (v x) ≤ P.U ‖x - q‖ :=
        max_le (P.bU _).1 ((min_le_right ..).trans (h.trans (P.bU _).1))
      exact max_le (le_trans (sub_nonpos.mpr hx) (le_max_right ..)) (le_max_right ..)

/-- A lower bound on bounded Lipschitz tests passes to any test with a relaxed energy
bound. No feasibility or boundedness assumption is needed on the latter. -/
theorem Upper.penalized_bound (h : Upper D u C) (hl : 0 ≤ l) {A : ℝ}
    (hb : ∀ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v → (∀ x, v x ∈ Icc 0 P.s) →
      A ≤ cost P D.w l p q v) : A ≤ C + l * penalty P D.w p q u := by
  let F := fun d : ℝ => C + d ^ 2 +
    l * ((1 + d) * penalty P D.w p q u + 2 * (d ^ 2 + d))
  have hc : Continuous F := by unfold F; fun_prop
  have h0 : F 0 = C + l * penalty P D.w p q u := by simp [F]
  rw [← h0]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  obtain ⟨J, f, hf, hi, herr, hE⟩ := h.2 (d ^ 2) (by positivity)
  obtain ⟨g, hg, bg, hg'⟩ := clip_cost D P p q hl hf
  have hh := penalty_near P p q h.1 hf.continuous hi herr hd'
  exact (hb J g hg bg).trans (hg'.trans (add_le_add hE (mul_le_mul_of_nonneg_left hh hl)))

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b r t : ℝ}

/-- Proposition 2. The selected function minimizes the penalized energy against all
Sobolev pairs, including for crossing profiles. It is ordered for aligned centers. -/
theorem Shells.penalized (P : Profiles) (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hl : 0 < l) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) :
    let D := S.domain B n
    ∃ u, P.Good u ∧ H1 D u (fderiv ℝ u) ∧ Aligned b p q u ∧
      ∀ v G, H1 D v G → cost P D.w l p q u ≤
        (∫ x, D.w x * ‖G x‖ ^ 2) + l * penalty P D.w p q v := by
  obtain ⟨u, hu, ho, hmin⟩ := S.selected P hB hb hR l hl p q hp hq
  exact ⟨u, hu, h1_lipschitz _ hu.1, ho, fun _ _ h =>
    (h.upper (S.le_one B)).penalized_bound hl.le hmin⟩

/-- The soft comparison against Sobolev tests, including independent radial motions
when the starting centers already lie on opposite rays. -/
theorem Shells.penalized_compare (P : Profiles) (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hl : 0 < l) {e : Space n} (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t)
    (hr : r ≤ b) (ht : t ≤ b) :
    let D := S.domain B n
    ∃ u, P.Good u ∧ H1 D u (fderiv ℝ u) ∧ Ordered r t e u ∧
      ∀ v G, H1 D v G → cost P D.w l (r • e) ((-t) • e) u ≤
        (∫ x, D.w x * ‖G x‖ ^ 2) + l * penalty P D.w p q v := by
  obtain ⟨u, hu, ho, hmin⟩ := (S.selected P hB hb hR).soft_compare hl he hp hq hr ht
  exact ⟨u, hu, h1_lipschitz _ hu.1, ho, fun _ _ h =>
    (h.upper (S.le_one B)).penalized_bound hl.le hmin⟩

end Weighted
