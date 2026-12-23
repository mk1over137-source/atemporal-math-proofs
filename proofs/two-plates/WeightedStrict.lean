-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedDipoleBound
public import WeightedCore
public import WeightedSlope
public import WeightedEndpoint

@[expose] public section

/-! # A strict outward decrease from the spherical dipole estimate -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

open scoped Topology

variable {n : ℕ} {D : Domain n} {u : Space n → ℝ} {e : Space n}
variable {l r t α β s ε δ c k V : ℝ}

/-- The slope budget controls the high reaction. Separation controls the low
reaction with the opposite sign. The difference gives a positive main term
in the signed moment. -/
theorem Ordered.tilt_moment_lower (ho : Ordered r t e u) (hα : 0 ≤ α) (hs : 0 < s)
    (hε : ε ∈ Icc (0 : ℝ) 1) (hpos : 0 < ε) (hu : (tiltProfiles α β ε hα hs.le hε).Good u)
    (he : ‖e‖ = 1) (hr : r ∈ Icc 0 D.B) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (hδ : 0 < δ) (hd : δ ≤ 2 * D.B) (hc : 0 ≤ c)
    (hg : β + (s + ε * α) + c * (2 * D.B) ^ n ≤ r + t)
    (hn : NeumannEquation D (tiltProfiles α β ε hα hs.le hε) l (r • e) ((-t) • e) u)
    (hz : ∀ z, HasDerivAt (fun x : ℝ =>
        cost (tiltProfiles α β ε hα hs.le hε) D.w l (x • e) ((-t) • e) u) z r → -k ≤ z) :
    let P := tiltProfiles α β ε hα hs.le hε
    let q := (-t) • e
    c * (cost P D.w l (r • e) q u / P.s) - k / (2 * ε * δ ^ (n - 1)) ≤
      moment D P l δ (r • e) q e u := by
  intro P q
  obtain ⟨z, hder, hle⟩ := ho.tilt_slope (D := D) hα hs.le hε hu he hr.1
    ((neg_nonpos.mpr ht).trans hr.1) hl hδ q
  have hlow := tilt_dipole_low (D := D) hα hs.le hε hu he hr hδ hd hc hg
  have hmax : 0 < P.s := add_pos_of_pos_of_nonneg hs (mul_nonneg hpos.le hα)
  refine le_trans ?_ (hn.dipole_bound hu hl hδ hc hmax hlow)
  rw [sub_eq_add_neg, add_comm, ← neg_div]
  apply add_le_add_left
  apply (div_le_iff₀ (by positivity)).mpr
  exact ((hz z hder).trans hle).trans_eq (by ring)

/-- The slope error tends to zero after cancelling one factor of the tilt.
The energy term tends to the strictly positive number c V / s. -/
private theorem small_tilt {C W g : ℝ} (hc : 0 < c) (hV : 0 < V) (hs : 0 < s)
    (hg : 0 < g) (hδ : 0 < δ) (α : ℝ) (n : ℕ) :
    ∃ ε ∈ Ioc (0 : ℝ) (1 / 2), C * (ε * α) <
      c * ((V - ε ^ 2) / (s + ε * α)) -
        ((W + 2) * ε ^ 2 / g) / (2 * ε * δ ^ (n - 1)) := by
  let f := fun x : ℝ => c * ((V - x ^ 2) / (s + x * α)) -
    ((W + 2) * x / g) / (2 * δ ^ (n - 1)) - C * (x * α)
  have hf : ContinuousAt f 0 := by
    have hn : s + 0 * α ≠ 0 := by simpa using hs.ne'
    unfold f
    fun_prop (disch := positivity)
  have hp : 0 < f 0 := by simpa [f] using mul_pos hc (div_pos hV hs)
  obtain ⟨ε, hε, he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT
    (show (0 : ℝ) < 1 / 2 by norm_num))).and
      ((hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hp))).exists
  have hpos := hε.1
  refine ⟨ε, hε, ?_⟩
  rw [show ((W + 2) * ε ^ 2 / g) / (2 * ε * δ ^ (n - 1)) =
    ((W + 2) * ε / g) / (2 * δ ^ (n - 1)) by field_simp]
  exact sub_pos.mp he

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b a d : ℝ}

private theorem exclude_plate_equality (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 < α) (hβ : 0 ≤ β) (hs : 0 < s) (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b)
    (ha : 0 ≤ a) (had : a < d) (hd : d ≤ b) (hgap : α + β + s ≤ a + t)
    (hδ : 0 < δ) (hδα : δ ≤ α) (hδB : b + δ < B)
    (hgreen : DipoleBound (S.domain B n) d δ)
    (hv : 0 < (plateValue (S.domain B n) α β s (a • e) ((-t) • e)).toReal)
    (heq : plateValue (S.domain B n) α β s (a • e) ((-t) • e) =
      plateValue (S.domain B n) α β s (d • e) ((-t) • e)) : False := by
  let D := S.domain B n
  let V := (plateValue D α β s (a • e) ((-t) • e)).toReal
  let W := ∫ x, D.w x
  let c := α / 2 / (2 * B) ^ n
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨C, _, hC⟩ := hgreen
  obtain ⟨ε, hε, hsmall⟩ := small_tilt (C := C) (W := W) hc hv hs (sub_pos.mpr had) hδ α n
  have hε' : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2.trans (by norm_num)⟩
  let P := tiltProfiles α β ε hα.le hs.le hε'
  have hw := S.plate_witness hB hb hR hα.le hβ hs hε' hε.1 he ht ha had hd hgap heq
  have hη := mul_pos hε.1 hα
  have hcore := D.tilt_core hα.le hδα hδB hη (V + ε ^ 2 * W)
  obtain ⟨l, hl, ⟨r, hr, u, hu, ho, hn, hcost, hz⟩, hbnd⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hw.and hcore)).exists
  have hr' : r ∈ Icc 0 b := ⟨ha.trans hr.1, hr.2.trans hd⟩
  have hp : ‖r • e‖ ≤ b := by simpa [norm_smul, he, abs_of_nonneg hr'.1] using hr'.2
  have hnear := hbnd hs.le hε' le_rfl hp hu hcost.2
  have hm := hC he ⟨hr'.1, hr.2⟩ ht.1 hu ho hn hη (fun x hx => hnear x hx.le)
  have hshift : β + (s + ε * α) + c * (2 * D.B) ^ n ≤ r + t := by
    have hscale : c * (2 * D.B) ^ n = α / 2 :=
      div_mul_cancel₀ _ (by change (2 * B) ^ n ≠ 0; positivity)
    rw [hscale]
    linarith only [hgap, hr.1, mul_le_mul_of_nonneg_right hε.2 hα.le]
  have hδ' : δ ≤ 2 * D.B := by change δ ≤ 2 * B; linarith only [hδB, ht.1, ht.2, hB]
  have hlow := ho.tilt_moment_lower hα.le hs hε' hε.1 hu he ⟨hr'.1, hr'.2.trans hb⟩
    ht.1 hl.le hδ hδ' hc.le hshift hn hz
  have hs' : 0 ≤ P.s := add_nonneg hs.le hη.le
  exact hsmall.not_ge ((sub_le_sub (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hcost.1 hs') hc.le) le_rfl).trans (hlow.trans hm))

/-- Moving a positive-radius high plate strictly outward decreases its cost,
assuming the dipole estimate at every interior core radius. The fixed plate
may be a point, and the original separation may equal the sharp threshold. -/
theorem Shells.plate_strict_first (hgreen : ∀ δ, 0 < δ → d + δ < b → b + δ < B →
      DipoleBound (S.domain B n) d δ)
    (hb : b < B) (hR : ∀ i, b ≤ S.R i) (hα : 0 < α) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b) (ha : 0 ≤ a) (had : a < d) (hd : d < b)
    (hgap : α + β + s ≤ a + t) :
    plateValue (S.domain B n) α β s (d • e) ((-t) • e) <
      plateValue (S.domain B n) α β s (a • e) ((-t) • e) := by
  have hB := (ht.1.trans ht.2).trans_lt hb
  have hp : ‖a • e‖ = a := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ha]
  have hq : ‖(-t) • e‖ = t := by rw [norm_smul, norm_neg, he, mul_one, Real.norm_of_nonneg ht.1]
  have hsep : α + β + s ≤ ‖a • e - (-t) • e‖ := by
    rwa [← sub_smul, sub_neg_eq_add, norm_smul, he, mul_one,
      Real.norm_of_nonneg (add_nonneg ha ht.1)]
  have hmono := (S.plates hB hb.le hR hα.le hβ hs he (hp.le.trans had.le) hq.le hd.le ht.2).1
  rw [hp, hq] at hmono
  refine hmono.lt_of_ne (fun heq => ?_)
  obtain ⟨hv, hf⟩ := S.plate_pos_finite hB hb.le hR hα.le hβ hs (hp.le.trans
    (had.le.trans hd.le)) (hq.le.trans ht.2) hsep
  obtain ⟨δ, hδ, hu⟩ := exists_between (lt_min hα (lt_min (sub_pos.mpr hd) (sub_pos.mpr hb)))
  have hδB := add_lt_of_lt_sub_left (lt_min_iff.mp (lt_min_iff.mp hu).2).2
  have hδd := add_lt_of_lt_sub_left (lt_min_iff.mp (lt_min_iff.mp hu).2).1
  exact exclude_plate_equality S hB hb.le hR hα hβ hs he ht ha had hd.le hgap hδ
    (lt_min_iff.mp hu).1.le hδB (hgreen δ hδ hδd hδB)
    (ENNReal.toReal_pos hv.ne' hf) heq.symm

end Weighted
