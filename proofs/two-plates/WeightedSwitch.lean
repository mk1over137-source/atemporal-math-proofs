-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedContact
public import WeightedAngular

@[expose] public section

/-! # An ordered folded minimizer cannot change branches on the facing segment -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] {S : Shells ι} {B α β s : ℝ}
  {p j a d : Space n} {v : Space n → ℝ} {hs : 0 < s}

private theorem no_contact {T : Set (Space n)} (ht : IsPreconnected T)
    {f g : Space n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ T, f x = g x → ∀ᶠ y in 𝓝 x, f y = g y)
    (ha : a ∈ T) (hne : f a ≠ g a) : ∀ x ∈ T, f x ≠ g x := by
  have ho (x : Space n) (hx : x ∈ T) :
      ∀ᶠ y in 𝓝[T] x, f x = g x ↔ f y = g y := by
    by_cases he : f x = g x
    · filter_upwards [(h x hx he).filter_mono nhdsWithin_le_nhds] with y hy
      exact iff_of_true he hy
    · have ht' := (hf.continuousAt.ne_iff_eventually_ne hg.continuousAt).mp he
      filter_upwards [ht'.filter_mono nhdsWithin_le_nhds] with y hy
      exact iff_of_false he hy
  intro x hx
  exact fun he => hne ((ht.induction₂ (fun z y => f z = g z ↔ f y = g y) ho
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hx).mpr he)

/-- Geometric and separation conditions for the facing segment in the reflected pair. -/
def Facing (B α β : ℝ) (p j x : Space n) : Prop :=
  ‖x‖ < B ∧ 0 < ⟪x, j⟫_ℝ ∧ ‖x - p‖ < ‖mirror j x - p‖ ∧
    ‖mirror j x - (-p)‖ < ‖x - (-p)‖ ∧ α < ‖mirror j x - p‖ ∧ β < ‖x - (-p)‖

variable (hv : LipschitzWith 1 v) (hv' : ∀ z, v z ∈ Icc 0 s)
  (hm : Minimizes (plateProfiles α β hs.le) (S.domain B n) p (-p) v (fderiv ℝ v))
  (hf : ∀ x ∈ segment ℝ a d, Facing B α β p j x)

include hv hv' hm hf in
private theorem no_end_contacts (ha : v a = s) (hd : v (mirror j d) = 0) :
    ∀ x ∈ segment ℝ a d, 0 < v x ∧ v (mirror j x) < s := by
  have ht := (convex_segment (𝕜 := ℝ) a d).isPreconnected
  have hlo (x : Space n) (hx : x ∈ segment ℝ a d) (hz : v x = 0) :
      ∀ᶠ y in 𝓝 x, v y = 0 := by
    obtain ⟨hb, _, _, _, _, hβ⟩ := hf x hx
    exact hm.low_contact hv hb (fun z => (hv' z).1)
      (lt_min hs (lt_max_of_lt_right (sub_pos.mpr hβ))) hz
  have hhi (x : Space n) (hx : x ∈ segment ℝ a d) (hz : v (mirror j x) = s) :
      ∀ᶠ y in 𝓝 x, v (mirror j y) = s := by
    obtain ⟨hb, _, _, _, hα, _⟩ := hf x hx
    have hb' : ‖mirror j x‖ < B := ((mirror j).norm_map _).trans_lt hb
    have h := hm.high_contact hv hb' (fun z => (hv' z).2)
      (max_lt hs (sub_lt_self _ (lt_max_of_lt_right (sub_pos.mpr hα)))) hz
    exact (mirror j).continuous.continuousAt.eventually h
  intro x hx
  refine ⟨lt_of_le_of_ne (hv' x).1 (Ne.symm ?_), lt_of_le_of_ne (hv' _).2 ?_⟩
  · exact no_contact ht hv.continuous (continuous_const (y := (0 : ℝ))) hlo
      (left_mem_segment ..) (ha.trans_ne hs.ne') x hx
  exact no_contact ht (hv.continuous.comp (mirror j).continuous)
    (continuous_const (y := s)) hhi (right_mem_segment ..) (hd.trans_ne hs.ne) x hx

private theorem collar_slack {x : Space n} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hp : ‖p‖ < B) (ha : PlateAdmissible B α β s p (-p) v)
    (hd : Facing B α β p j x) (hl : 0 < v x) (hu : v (mirror j x) < s)
    (he : v x = v (mirror j x)) :
    v x < (plateProfiles α β hs.le).U ‖x - (-p)‖ ∧
      (plateProfiles α β hs.le).L ‖mirror j x - p‖ < v (mirror j x) := by
  obtain ⟨hx, _, h₁, h₂, h₃, h₄⟩ := hd
  have hc := mem_closedBall_zero_iff.mpr hx.le
  have hc' := mem_closedBall_zero_iff.mpr (((mirror j).norm_map x).trans_lt hx).le
  have hm := (abs_le.mp (plate_deviation hα hp.le ha.1 ha.2.1 hc)).1
  have hn := (abs_le.mp (plate_deviation hβ ((norm_neg p).le.trans hp.le)
    ha.1 ha.2.2 hc')).2
  have hm' := max_lt (sub_pos.mpr h₃) (sub_lt_sub_right h₁ α)
  have hn' := max_lt (sub_pos.mpr h₄) (sub_lt_sub_right h₂ β)
  refine ⟨lt_min (he.trans_lt hu) (lt_max_of_lt_right ?_),
    max_lt (hl.trans_eq he) ?_⟩
  · linarith only [hn, hn', he]
  rw [max_eq_right (sub_pos.mpr h₃).le]
  linarith only [hm, hm', he]

include hv hv' hm hf in
private theorem strict_on_chord (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : ‖p‖ < B)
    (ha : PlateAdmissible B α β s p (-p) v) (hl : v a = s) (hr : v (mirror j d) = 0)
    (ho : ∀ x, 0 < ⟪x, j⟫_ℝ → v (mirror j x) ≤ v x) :
    ∀ x ∈ segment ℝ a d, v (mirror j x) < v x := by
  have hsides := no_end_contacts (hs := hs) hv hv' hm hf hl hr
  have ht := (convex_segment (𝕜 := ℝ) a d).isPreconnected
  have hc (x : Space n) (hx : x ∈ segment ℝ a d) (he : v x = v (mirror j x)) :
      ∀ᶠ y in 𝓝 x, v y = v (mirror j y) := by
    have h := hf x hx
    have ho' : ∀ᶠ y in 𝓝 x, v (mirror j y) ≤ v y := by
      have hh : Continuous (fun y => ⟪y,j⟫_ℝ) := by fun_prop
      exact (hh.continuousAt.eventually (lt_mem_nhds h.2.1)).mono ho
    obtain ⟨hU, hL⟩ := collar_slack (hs := hs) hα hβ hp ha h
      (hsides x hx).1 (hsides x hx).2 he
    exact hm.mirror_contact hv _ h.1 ho' hU hL he
  have hne : v d ≠ v (mirror j d) :=
    ne_of_gt (hr.trans_lt (hsides d (right_mem_segment ..)).1)
  intro x hx
  exact lt_of_le_of_ne (ho x (hf x hx).2.1) (Ne.symm (no_contact ht hv.continuous
    (hv.continuous.comp (mirror j).continuous) hc (right_mem_segment ..) hne x hx))

private theorem branch_switch {u : Space n → ℝ} (hu : LipschitzWith 1 u)
    (hua : u a = s) (hud : u d = 0)
    (hr : ∀ x, polarize j u x ∈ Icc 0 s)
    (hl : 0 < ⟪a, j⟫_ℝ) (hd : 0 < ⟪d, j⟫_ℝ)
    (hn : ∀ x ∈ segment ℝ a d, u x ≠ u (mirror j x)) : False := by
  have hu₁ := (hr a).2
  have hu₂ := (hr (mirror j d)).1
  rw [polarize_pos hl.le] at hu₁
  have hz : ⟪mirror j d, j⟫_ℝ ≤ 0 := by rw [mirror_inner]; exact neg_nonpos.mpr hd.le
  rw [polarize_neg hz] at hu₂
  have hf := hu.continuous.sub (hu.continuous.comp (mirror j).continuous)
  obtain ⟨x, hx, he⟩ := (convex_segment (𝕜 := ℝ) a d).isPreconnected.intermediate_value
    (right_mem_segment ..) (left_mem_segment ..) hf.continuousOn
    (show (0 : ℝ) ∈ Icc (u d - u (mirror j d)) (u a - u (mirror j a)) by
      rw [hud, hua]
      exact ⟨sub_nonpos.mpr (le_min_iff.mp hu₂).1, sub_nonneg.mpr (max_le_iff.mp hu₁).2⟩)
  exact hn x hx (sub_eq_zero.mp he)

/-- A minimizing function and its reflection must switch order between
the two facing endpoints. The folded solution has strict contrast there
and throughout the connecting segment, ruling out such a switch. -/
theorem Shells.no_switch (S : Shells ι) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) :
    AngularSwitch (S.domain B n) α β hs := by
  intro a d p q u hp hu ha hh hap hdq hf
  obtain ⟨hv, hv', hplate, hm⟩ := hh
  let j := p + q
  let v := polarize j u
  have hl := hf a (left_mem_segment ..)
  have hr := hf d (right_mem_segment ..)
  have hua := ha.2.1 a (mem_closedBall_zero_iff.mpr hl.1.le) hap
  have hud := ha.2.2 d (mem_closedBall_zero_iff.mpr hr.1.le) hdq
  have hva : v a = s := by
    refine le_antisymm (hv' a).2 ?_
    rw [show v a = _ from polarize_pos hl.2.1.le, hua]
    exact le_max_left ..
  have hvd : v (mirror j d) = 0 := by
    refine le_antisymm ?_ (hv' _).1
    have hneg : ⟪mirror j d, j⟫_ℝ ≤ 0 := by
      rw [mirror_inner]
      exact neg_nonpos.mpr hr.2.1.le
    rw [show v (mirror j d) = _ from polarize_neg hneg, mirror_square, hud]
    exact min_le_right ..
  have hc := strict_on_chord (hs := hs) (a := a) (d := d) (j := j) hv hv' hm hf
    hα hβ hp hplate hva hvd (fun _ h => polarize_order h.le)
  have hn (x : Space n) (hx : x ∈ segment ℝ a d) : u x ≠ u (mirror j x) := by
    intro he
    have h := hc x hx
    have hpos : 0 ≤ ⟪x, j⟫_ℝ := (hf x hx).2.1.le
    have hneg : ⟪mirror j x, j⟫_ℝ ≤ 0 := by rw [mirror_inner]; exact neg_nonpos.mpr hpos
    rw [polarize_pos hpos, polarize_neg hneg, mirror_square, he, max_self, min_self] at h
    exact lt_irrefl _ h
  exact branch_switch hu hua hud hv' hl.2.1 hr.2.1 hn

end Weighted
