-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedProxyBase
public import WeightedProxyBudget
public import WeightedStrict

@[expose] public section

/-! # Strict motion of a point via shrinking plates -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

open scoped Topology

variable {n : ℕ} {e : Space n} {t β s : ℝ}

/-- Choose the tilt before the radius. The volume error in the slope costs
only one power of the radius after division by the area factor. -/
private theorem small_proxy {C c V g H : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hV : 0 < V) (hs : 0 < s) (hg : 0 < g) (hH : 0 < H) (hn : 1 ≤ n) (A : ℝ) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) H, 0 < V - (A + 1) * x ^ n ∧
      C * ε < c * ((V - (A + 1) * x ^ n) / (s - x + ε * x)) -
        ((A + 2) * x ^ n / g) / (2 * ε * x ^ (n - 1)) := by
  obtain ⟨ε, he, he'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 by norm_num)
    (div_pos (mul_pos hc (div_pos hV hs)) hC))
  have hce := (lt_div_iff₀' hC).mp (lt_min_iff.mp he').2
  let f := fun x : ℝ => c * ((V - (A + 1) * x ^ n) / (s - x + ε * x)) -
    ((A + 2) * x / g) / (2 * ε)
  have hf : ContinuousAt f 0 := by
    have hu : s - 0 + ε * 0 ≠ 0 := by simpa using hs.ne'
    unfold f
    fun_prop (disch := positivity)
  have hn' : n ≠ 0 := by omega
  have hc0 : C * ε < f 0 := by simpa [f, zero_pow hn'] using hce
  have hv' : ContinuousAt (fun x : ℝ => V - (A + 1) * x ^ n) 0 := by fun_prop
  have hp : 0 < V - (A + 1) * (0 : ℝ) ^ n := by simpa [zero_pow hn'] using hV
  obtain ⟨x, hx, hp', hx'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hH)).and
    (((hv'.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hp)).and
      ((hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hc0)))).exists
  have hxp := hx.1
  refine ⟨ε, ⟨he, (lt_min_iff.mp he').1.le⟩, x, hx, hp', ?_⟩
  have hpow : x ^ n = x * x ^ (n - 1) := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ' x (n - 1)
  rw [show ((A + 2) * x ^ n / g) / (2 * ε * x ^ (n - 1)) =
    ((A + 2) * x / g) / (2 * ε) by rw [hpow]; field_simp]
  exact hx'

private theorem pos_dim_of_unit (he : ‖e‖ = 1) : 1 ≤ n := by
  by_contra! h
  have h0 : n = 0 := by omega
  subst n
  have hz : e = 0 := Subsingleton.elim _ _
  simp [hz] at he

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b a d : ℝ}

private theorem exclude_point_equality (hgreen : UniformDipoleBound (S.domain B n) b)
    (hb : b < B) (hR : ∀ i, b ≤ S.R i) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b) (ha : 0 ≤ a) (had : a < d) (hd : d < b)
    (hgap : β + s < a + t)
    (hv : 0 < (plateValue (S.domain B n) 0 β s (a • e) ((-t) • e)).toReal)
    (hf : plateValue (S.domain B n) 0 β s (a • e) ((-t) • e) ≠ ⊤)
    (heq : plateValue (S.domain B n) 0 β s (a • e) ((-t) • e) =
      plateValue (S.domain B n) 0 β s (d • e) ((-t) • e)) : False := by
  let D := S.domain B n
  let V := (plateValue D 0 β s (a • e) ((-t) • e)).toReal
  let A := volume.real (ball (0 : Space n) 1)
  let c := (a + t - (β + s)) / (2 * B) ^ n
  have hB := (ht.1.trans ht.2).trans_lt hb
  have hc : 0 < c := div_pos (sub_pos.mpr hgap) (by positivity)
  obtain ⟨C, hC, hg⟩ := hgreen
  obtain ⟨ε, hε, x, hx, hl, hsmall⟩ := small_proxy hC hc hv hs (sub_pos.mpr had)
    (lt_min hs (lt_min (sub_pos.mpr hb) (sub_pos.mpr hd))) (pos_dim_of_unit he) A
  have hxs := (lt_min_iff.mp hx.2).1
  have hbX : b + x < B := add_lt_of_lt_sub_left (lt_min_iff.mp (lt_min_iff.mp hx.2).2).1
  have hdX : d + x < b := add_lt_of_lt_sub_left (lt_min_iff.mp (lt_min_iff.mp hx.2).2).2
  have hε' : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2⟩
  let P := tiltProfiles x β ε hx.1.le (sub_pos.mpr hxs).le hε'
  have hw := S.proxy_witness hB hb.le hR hβ hx.1 hxs hε' he ht ha had hd.le heq hf hl.le
  have hη := mul_pos hε.1 hx.1
  have hcore := D.tilt_core hx.1.le le_rfl hbX hη V
  obtain ⟨l, hl', ⟨r, hr, u, hu, ho, hn, hcost, hz⟩, hbnd⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hw.and hcore)).exists
  have hr' : r ∈ Icc 0 b := ⟨ha.trans hr.1, hr.2.trans hd.le⟩
  have hp : ‖r • e‖ ≤ b := by simpa [norm_smul, he, abs_of_nonneg hr'.1] using hr'.2
  have hnear := hbnd (sub_pos.mpr hxs).le hε' le_rfl hp hu hcost.2
  have hrx : r + x < b := (add_le_add hr.2 le_rfl).trans_lt hdX
  have hm := hg x hx.1 hbX he hr' hrx ht.1 hu ho hn hη (fun y hy => hnear y hy.le)
  rw [show C / x * (ε * x) = C * ε by have hp' := hx.1; field_simp] at hm
  have hshift : β + (s - x + ε * x) + c * (2 * D.B) ^ n ≤ r + t := by
    have hscale : c * (2 * D.B) ^ n = a + t - (β + s) :=
      div_mul_cancel₀ _ (by change (2 * B) ^ n ≠ 0; positivity)
    rw [hscale]
    linarith only [hr.1, mul_le_of_le_one_left hx.1.le hε.2]
  have hx' : x ≤ 2 * D.B := by change x ≤ 2 * B; linarith only [hbX, ht.1, ht.2, hB]
  have hlow := ho.tilt_moment_lower hx.1.le (sub_pos.mpr hxs) hε' hε.1 hu he
    ⟨hr'.1, hr'.2.trans hb.le⟩ ht.1 hl'.le hx.1 hx' hc.le hshift hn hz
  have hs' : 0 ≤ P.s := add_nonneg (sub_pos.mpr hxs).le hη.le
  exact hsmall.not_ge ((sub_le_sub (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hcost.1 hs') hc.le) le_rfl).trans (hlow.trans hm))

/-- Moving a high point strictly outward decreases its cost under the
uniform dipole estimate. An intermediate point gives strict separation even
when the original separation attained the minimum allowed value. -/
theorem Shells.point_strict_first (hgreen : UniformDipoleBound (S.domain B n) b)
    (hb : b < B) (hR : ∀ i, b ≤ S.R i) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b) (ha : 0 ≤ a) (had : a < d) (hd : d < b)
    (hgap : β + s ≤ a + t) :
    plateValue (S.domain B n) 0 β s (d • e) ((-t) • e) <
      plateValue (S.domain B n) 0 β s (a • e) ((-t) • e) := by
  obtain ⟨m, ham, hmd⟩ := exists_between had
  have hm := ha.trans ham.le
  have hsep : β + s < m + t := hgap.trans_lt (add_lt_add_left ham _)
  have hB := (ht.1.trans ht.2).trans_lt hb
  have hp : ‖a • e‖ = a := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ha]
  have hp' : ‖m • e‖ = m := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hm]
  have hq : ‖(-t) • e‖ = t := by rw [norm_smul, norm_neg, he, mul_one, Real.norm_of_nonneg ht.1]
  have hmb := hmd.le.trans hd.le
  have hleft := (S.plates hB hb.le hR le_rfl hβ hs he (hp.le.trans ham.le) hq.le hmb ht.2).1
  have hright := (S.plates hB hb.le hR le_rfl hβ hs he (hp'.le.trans hmd.le) hq.le hd.le ht.2).1
  rw [hp, hq] at hleft
  rw [hp', hq] at hright
  refine lt_of_lt_of_le (hright.lt_of_ne (fun heq => ?_)) hleft
  have hdist : 0 + β + s ≤ ‖m • e - (-t) • e‖ := by
    rw [zero_add, ← sub_smul, sub_neg_eq_add, norm_smul, he, mul_one,
      Real.norm_of_nonneg (add_nonneg hm ht.1)]
    exact hsep.le
  obtain ⟨hv, hf⟩ := S.plate_pos_finite hB hb.le hR le_rfl hβ hs
    (hp'.le.trans hmb) (hq.le.trans ht.2) hdist
  exact exclude_point_equality S hgreen hb hR hβ hs he ht hm hmd hd hsep
    (ENNReal.toReal_pos hv.ne' hf) hf heq.symm

end Weighted
