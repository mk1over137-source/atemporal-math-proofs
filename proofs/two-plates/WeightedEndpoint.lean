-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedTilt
public import WeightedEnvelope

@[expose] public section

/-! # A small soft derivative forced by equal hard endpoint values -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {n : ℕ} {D : Domain n} {P : Profiles} {p q e : Space n}
variable {l b a d t ε : ℝ}

/-- A hard minimizer supplies a trial for every penalty. -/
theorem Selected.soft_le_hard (h : Selected P D b) (hw : ∀ x, D.w x ≤ 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) (hl : 0 < l) (hfin : M P D p q ≠ ⊤) :
    softValue D P l p q ≤ (M P D p q).toReal := by
  obtain ⟨u, hu, _, _, hf, he⟩ := h.realize hw hp hq hfin
  have hz : penalty P D.w p q u ≤ 0 := by
    simpa using hf.penalty_le_error hu.1.continuous (by simp)
  have hn : 0 ≤ energy D.w u := integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  refine (softValue_le hl hu D p q).trans ?_
  change ENNReal.ofReal (energy D.w u) = _ at he
  rw [← he, ENNReal.toReal_ofReal hn, cost]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hl.le hz)

/-- A strict lower bound for the hard value eventually bounds every soft
minimum. This statement also permits infinite hard cost. -/
theorem Selected.eventually_soft_lower (h : Selected P D b) (hp : ‖p‖ ≤ b)
    (hq : ‖q‖ ≤ b) {C : ℝ} (hC : ENNReal.ofReal C < M P D p q) :
    ∀ᶠ l : ℝ in atTop, C ≤ softValue D P l p q := by
  by_contra hfail
  have hm (l : ℝ) (hl : 0 < l) :
      ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧ (∀ x, v x ∈ Icc 0 P.s) ∧
        cost P D.w l p q v ≤ C := by
    obtain ⟨m, hm, he⟩ := frequently_atTop.mp (not_eventually.mp hfail) l
    obtain ⟨u, hu, _, hmin⟩ := h m (hl.trans_le hm) p q hp hq
    have hle : cost P D.w m p q u ≤ softValue D P m p q := by
      refine le_csInf ⟨_, u, hu, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hmin _ v hv.1 hv.2
    have hn (L : ℝ → ℝ) (y : Space n) (w : Space n → ℝ) : 0 ≤ loss D.w L y w :=
      integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
    have hnn : 0 ≤ penalty P D.w p q u := add_nonneg (hn _ _ _) (hn _ _ _)
    refine ⟨P.K, u, hu.1, hu.2, le_trans ?_ (hle.trans (not_le.mp he).le)⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm hnn)
  obtain ⟨u, hu, _, hf, he⟩ := h.hard_fixed hp hq hm
  exact hC.not_ge ((le_trial (h1_lipschitz D hu.1) (.of_forall hf)).trans
    (ENNReal.ofReal_le_ofReal he))

/-- Monotonicity for a displacement of the first center only. -/
theorem Selected.soft_first (h : Selected P D b) (hl : 0 < l) (he : ‖e‖ = 1)
    (ht : t ∈ Icc 0 b) (ha : 0 ≤ a) (had : a ≤ d) (hd : d ≤ b) :
    softValue D P l (d • e) ((-t) • e) ≤ softValue D P l (a • e) ((-t) • e) := by
  obtain ⟨u, hu, _, hmin⟩ := h.soft_aligned hl he ⟨ha, had⟩ ⟨ht.1, le_rfl⟩ hd ht.2
  have hp : ‖a • e‖ ≤ b := by simpa [norm_smul, he, abs_of_nonneg ha] using had.trans hd
  have hq : ‖(-t) • e‖ ≤ b := by simpa [norm_smul, he, abs_of_nonneg ht.1] using ht.2
  obtain ⟨v, hv, _⟩ := h l hl (a • e) ((-t) • e) hp hq
  refine (softValue_le hl hu D _ _).trans (le_csInf ⟨_, v, hv, rfl⟩ ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact hmin _ w hw.1 hw.2

private theorem soft_budget {V : ℝ≥0∞} (h : Selected P D b) (hw : ∀ x, D.w x ≤ 1)
    (ha : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) (hl : 0 < l) (hv : V ≠ ⊤)
    (hu : M P D p q ≤ V + ENNReal.ofReal (ε ^ 2 * ∫ x, D.w x)) :
    softValue D P l p q ≤ V.toReal + ε ^ 2 * ∫ x, D.w x := by
  have hf : V + ENNReal.ofReal (ε ^ 2 * ∫ x, D.w x) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hv, ENNReal.ofReal_ne_top⟩
  have hw' : 0 ≤ ∫ x, D.w x := integral_nonneg D.nn
  refine (h.soft_le_hard hw ha hq hl (ne_top_of_le_ne_top hf hu)).trans ?_
  have he := ENNReal.toReal_mono hf hu
  rwa [ENNReal.toReal_add hv ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg ε) hw')] at he

variable {ι : Type} [Fintype ι] (S : Shells ι) {B : ℝ}

private theorem budget_witness (P : Profiles) (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b)
    (ha : 0 ≤ a) (had : a < d) (hd : d ≤ b) (hε : 0 < ε) (V : ℝ)
    (hl : 0 < l)
    (hleft : softValue (S.domain B n) P l (a • e) ((-t) • e) ≤
      V + ε ^ 2 * ∫ x, (S.domain B n).w x)
    (hright : V - ε ^ 2 ≤ softValue (S.domain B n) P l (d • e) ((-t) • e)) :
    let D := S.domain B n
    let q := (-t) • e
    ∃ r ∈ Icc a d, ∃ u, P.Good u ∧ Ordered r t e u ∧ NeumannEquation D P l (r • e) q u ∧
      cost P D.w l (r • e) q u ∈ Icc (V - ε ^ 2) (V + ε ^ 2 * ∫ x, D.w x) ∧
      ∀ z, HasDerivAt (fun x : ℝ => cost P D.w l (x • e) q u) z r →
        -(((∫ x, D.w x) + 2) * ε ^ 2 / (d - a)) ≤ z := by
  let D := S.domain B n
  let q := (-t) • e
  let k := ((∫ x, D.w x) + 2) * ε ^ 2 / (d - a)
  have hk : 0 < k := div_pos (mul_pos
    (add_pos_of_nonneg_of_pos (integral_nonneg D.nn) (by norm_num)) (sq_pos_of_pos hε))
    (sub_pos.mpr had)
  have hdrop : softValue D P l (a • e) q < softValue D P l (d • e) q + k * (d - a) := by
    unfold k D q
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr had.ne')]
    linarith only [hleft, hright, sq_pos_of_pos hε]
  obtain ⟨r, hr, u, hu, ho, hn, hu', hz⟩ :=
    S.soft_witness P hB hb hR he ht ha had hd hl hk hdrop
  refine ⟨r, hr, u, hu, ho, hn, ?_, hz⟩
  rw [hu']
  have h := S.selected (n := n) P hB hb hR
  exact ⟨hright.trans (h.soft_first hl he ht (ha.trans hr.1) hr.2 hd),
    (h.soft_first hl he ht ha hr.1 (hr.2.trans hd)).trans hleft⟩

/-- Equal endpoint values force a point of small derivative for every
sufficiently large penalty, with cost controlled by the original hard value. -/
theorem Shells.plate_witness {α β s : ℝ} (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (hε : ε ∈ Icc (0 : ℝ) 1) (hpos : 0 < ε)
    (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b) (ha : 0 ≤ a) (had : a < d) (hd : d ≤ b)
    (hgap : α + β + s ≤ a + t)
    (heq : plateValue (S.domain B n) α β s (a • e) ((-t) • e) =
      plateValue (S.domain B n) α β s (d • e) ((-t) • e)) :
    let D := S.domain B n
    let q := (-t) • e
    let P := tiltProfiles α β ε hα hs.le hε
    let V := plateValue D α β s (a • e) q
    ∀ᶠ l : ℝ in atTop, ∃ r ∈ Icc a d, ∃ u, P.Good u ∧ Ordered r t e u ∧
      NeumannEquation D P l (r • e) q u ∧
      cost P D.w l (r • e) q u ∈ Icc (V.toReal - ε ^ 2)
        (V.toReal + ε ^ 2 * ∫ x, D.w x) ∧
      ∀ z, HasDerivAt (fun x : ℝ => cost P D.w l (x • e) q u) z r →
        -(((∫ x, D.w x) + 2) * ε ^ 2 / (d - a)) ≤ z := by
  intro D q P V
  have hp : ‖a • e‖ ≤ b := by simpa [norm_smul, he, abs_of_nonneg ha] using had.le.trans hd
  have hp' : ‖d • e‖ ≤ b := by simpa [norm_smul, he, abs_of_nonneg (ha.trans had.le)] using hd
  have hq : ‖q‖ ≤ b := by simpa [q, norm_smul, he, abs_of_nonneg ht.1] using ht.2
  have hsep : α + β + s ≤ ‖a • e - q‖ := by
    unfold q
    rwa [← sub_smul, sub_neg_eq_add, norm_smul, he, mul_one,
      Real.norm_of_nonneg (add_nonneg ha ht.1)]
  obtain ⟨hV, hf⟩ := S.plate_pos_finite hB hb hR hα hβ hs hp hq hsep
  have hlo : ENNReal.ofReal (V.toReal - ε ^ 2) < M P D (d • e) q := by
    refine lt_of_lt_of_le ?_ (S.plate_le_tilt hB hb hR hα hβ hs.le hε hp' hq)
    rw [← heq]
    have hreal : 0 < V.toReal := ENNReal.toReal_pos hV.ne' hf
    exact ((ENNReal.ofReal_lt_ofReal_iff hreal).mpr (sub_lt_self _ (sq_pos_of_pos hpos))).trans_eq
      (ENNReal.ofReal_toReal hf)
  have h := S.selected (n := n) P hB hb hR
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually_soft_lower hp' hq hlo]
    with l hl hright
  have hu := (S.tilt_bounds hB hb hR hα hβ hs.le hε hp hq hsep).2
  exact budget_witness S P hB hb hR he ht ha had hd hpos V.toReal hl
    (soft_budget h (S.le_one B) hp hq hl hf hu) hright

end Weighted
