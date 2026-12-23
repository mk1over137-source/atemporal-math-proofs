module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import PairVolume

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Pair
open Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-! How much of the intersection of two equal balls is close to the observer? -/

/-- Intersection of the two equal balls restricted to the observer's neighborhood. -/
def sectionLens (y x z : V) (R : ℝ) :=
  ball x R ∩ ball z R ∩ ball y (1.42*R)

lemma sectionLens_measurable (y x z : V) (R : ℝ) : MeasurableSet (sectionLens y x z R) :=
  (measurableSet_ball.inter measurableSet_ball).inter measurableSet_ball

lemma sectionLens_finite (y x z : V) (R : ℝ) : volume (sectionLens y x z R) < ⊤ :=
  (measure_mono inter_subset_right).trans_lt measure_ball_lt_top

lemma pv_mono {A B : Set V} (h : A ⊆ B) (hf : volume B < ⊤) :
    packVolume.real A ≤ packVolume.real B := by
  rw [volume_pack, volume_pack]
  exact mul_le_mul_of_nonneg_left (measureReal_mono h hf.ne) (by positivity)

lemma lens_pos : 0 < lens := by rw [lens_eq]; norm_num [a]

private lemma mid_eq (o v y : V) :
    ‖y-(o+v)‖^2 + ‖y-(o-v)‖^2 = 2*(‖y-o‖^2+‖v‖^2) := by
  rw [show y-(o+v) = y-o-v by abel, show y-(o-v) = y-o+v by abel,
    norm_sub_sq_real, norm_add_sq_real]
  ring

private lemma small_center {o v y : V} {R : ℝ} (hr : 0 < R)
    (h0 : ‖y-o‖^2+‖v‖^2 ≤ 2*R^2) (hv : ‖v‖ ≤ 0.71*R) :
    ∃ p : V, ‖p-o‖ + ‖v‖ ≤ 0.8*R ∧ ‖p-y‖ ≤ 1.22*R := by
  by_cases hy : ‖y-o‖ ≤ 1.22*R
  · exact ⟨o, by rw [sub_self,norm_zero]; linarith, by rwa [norm_sub_rev]⟩
  have hp : 0 < ‖y-o‖ := by linarith
  let t := 1.22*R/‖y-o‖
  have h1 : t ≤ 1 := by unfold t; rw [div_le_iff₀ hp]; linarith
  have h2 : 0 ≤ t := by unfold t; positivity
  have h3 : t * ‖y-o‖ = 1.22*R := div_mul_cancel₀ _ hp.ne'
  have hh : ‖y-o‖+‖v‖ ≤ 2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (‖y-o‖-‖v‖)]
  refine ⟨y-t • (y-o),?_,?_⟩
  · rw [show y-t • (y-o) - o = (1-t) • (y-o) by rw [sub_smul,one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  · rw [show y-t • (y-o) - y = -(t • (y-o)) by abel, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg h2, h3]

private lemma small_lens {o v y : V} {R : ℝ} (hr : 0 < R)
    (h0 : ‖y-o‖^2+‖v‖^2 ≤ 2*R^2) (hv : ‖v‖ ≤ 0.71*R) :
    (0.2*R)^3 ≤ packVolume.real (sectionLens y (o+v) (o-v) R) := by
  obtain ⟨p, hp, hy⟩ := small_center hr h0 hv
  rw [← volume_ball p (show 0 ≤ 0.2*R by positivity)]
  apply pv_mono _ (sectionLens_finite _ _ _ _)
  intro w hw
  rw [mem_ball,dist_eq_norm] at hw
  simp only [sectionLens,mem_inter_iff,mem_ball,dist_eq_norm]
  have ho : ‖w-o‖ ≤ ‖w-p‖+‖p-o‖ := norm_sub_le_norm_sub_add_norm_sub w p o
  rw [show w-(o+v)=w-o-v by abel,show w-(o-v)=w-o+v by abel]
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith [norm_sub_le (w-o) v]
  · linarith [norm_add_le (w-o) v]
  · linarith [norm_sub_le_norm_sub_add_norm_sub w p y]

private lemma half_lens {o v y : V} {R : ℝ} (hr : 0 < R)
    (h0 : ‖y-o‖^2+‖v‖^2 ≤ 2*R^2) (hv : 0.71*R ≤ ‖v‖) :
    packVolume.real (ball (o+v) R ∩ ball (o-v) R) ≤
      2*packVolume.real (sectionLens y (o+v) (o-v) R) := by
  let A := sectionLens y (o+v) (o-v) R
  let f : V → V := fun x => -x+(o+o)
  have he : MeasurePreserving f :=
    (measurePreserving_add_right volume (o+o)).comp
      (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving
  have hm := (sectionLens_measurable y (o+v) (o-v) R).nullMeasurableSet (μ := volume)
  have hsub : ball (o+v) R ∩ ball (o-v) R ⊆ A ∪ f ⁻¹' A := by
    intro x hx
    by_cases hy : x ∈ ball y (1.42*R)
    · exact Or.inl ⟨hx,hy⟩
    right
    simp only [mem_inter_iff,mem_ball,dist_eq_norm] at hx
    simp only [A,f,mem_preimage,sectionLens,mem_inter_iff,mem_ball,dist_eq_norm]
    rw [show -x+(o+o)-(o+v) = -(x-(o-v)) by abel, norm_neg,
        show -x+(o+o)-(o-v) = -(x-(o+v)) by abel, norm_neg]
    refine ⟨⟨hx.2,hx.1⟩,?_⟩
    simp only [mem_ball,dist_eq_norm,not_lt] at hy
    have hw := mid_eq o v x
    have hq : ‖x-o‖^2 + ‖v‖^2 ≤ R^2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hx.1.le 2,
        pow_le_pow_left₀ (norm_nonneg _) hx.2.le 2]
    have hm' := mid_eq o (x-o) y
    rw [show o+(x-o)=x by abel,show o-(x-o)= -x+(o+o) by abel, norm_sub_rev y x,
      norm_sub_rev y (-x+(o+o))] at hm'
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 1.42*R by positivity) hy 2,
      pow_le_pow_left₀ (show 0 ≤ 0.71*R by positivity) hv 2]
  have ht : volume A < ⊤ := sectionLens_finite _ _ _ _
  have hf : volume (f ⁻¹' A) < ⊤ := by rw [he.measure_preimage hm]; exact ht
  refine (pv_mono hsub (measure_union_lt_top ht hf)).trans ?_
  refine (measureReal_union_le A (f ⁻¹' A)).trans ?_
  change _ ≤ 2 * packVolume.real A
  rw [volume_pack, volume_pack, he.measureReal_preimage hm]
  exact le_of_eq (by ring)

private lemma full_lens {o v y : V} {R : ℝ} (hr : 0 < R)
    (h0 : ‖y-o‖^2+‖v‖^2 ≤ 2*R^2) (hv : 0.94*R ≤ ‖v‖) :
    packVolume.real (ball (o+v) R ∩ ball (o-v) R) ≤
      packVolume.real (sectionLens y (o+v) (o-v) R) := by
  apply pv_mono _ (sectionLens_finite _ _ _ _)
  intro x hx
  refine ⟨hx,?_⟩
  have hv' := pow_le_pow_left₀ (show 0 ≤ 0.94*R by positivity) hv 2
  have hy : ‖y-o‖ ≤ 1.06*R := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  simp only [mem_inter_iff,mem_ball,dist_eq_norm] at hx
  have hw := mid_eq o v x
  have hx' : ‖x-o‖ ≤ 0.35*R := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx.1.le 2,
      pow_le_pow_left₀ (norm_nonneg _) hx.2.le 2]
  rw [mem_ball,dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub x o y,norm_sub_rev y o]

private lemma mid_range {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.94) :
    1-s^2/a^2 ≤ lens * ((2+s)*(1-s)^2/4) := by
  have hf : 1-s^2/a^2 ≤ (1+s)*(1-s) := by norm_num [a,div_eq_mul_inv]; nlinarith
  apply hf.trans
  have hh : 1+s ≤ lens * ((2+s)*(1-s)/4) := by
    rw [lens_eq]
    unfold a
    nlinarith [mul_nonneg hs (show 0 ≤ 0.94-s by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1-s by linarith)]

private lemma top_range {s : ℝ} (hs : 0 ≤ s) (ht : s < a) :
    1-s^2/a^2 ≤ lens * ((2+s)*(1-s)^2/2) := by
  have hh : (a+s)/a^2 ≤ lens * (2+s)*2*(1-a) := by
    rw [lens_eq]
    norm_num [a,div_eq_mul_inv] at ht ⊢
    linarith
  have hs' : 0 < lens * (2+s) := mul_pos lens_pos (by linarith)
  have hm := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht.le)
  have hj := mul_le_mul_of_nonneg_left (sq_nonneg (1-2*a+s)) hs'.le
  norm_num [a,div_eq_mul_inv] at hm hj ⊢
  linarith only [hm,hj]

theorem lens_bound {y x z : V} {R : ℝ} (hr : 0 < R)
    (h0 : ‖y-x‖^2+‖y-z‖^2 ≤ 4*R^2) :
    max (1-(‖x-z‖/(2*R))^2/a^2) 0 ≤
      lens * packVolume.real (sectionLens y x z R) / R^3 := by
  have hn : 0 ≤ lens * packVolume.real (sectionLens y x z R) / R^3 :=
    div_nonneg (mul_nonneg lens_pos.le measureReal_nonneg) (by positivity)
  apply max_le _ hn
  let o := (2:ℝ)⁻¹ • (x+z)
  let v := (2:ℝ)⁻¹ • (x-z)
  have hx : o+v=x := by unfold o v; module
  have hz : o-v=z := by unfold o v; module
  have hd : ‖x-z‖/(2*R) = ‖v‖/R := by
    unfold v; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]; ring
  rw [hd]
  by_cases hlt : ‖v‖/R < a
  · rw [← hx,← hz] at h0 ⊢
    have h1 : ‖y-o‖^2+‖v‖^2 ≤ 2*R^2 := by linarith [mid_eq o v y]
    have hv : ‖v‖ < R := by
      rw [div_lt_iff₀ hr] at hlt
      unfold a at hlt
      linarith
    by_cases hl : ‖v‖ ≤ 0.71*R
    · have he := small_lens hr h1 hl
      refine (show 1-(‖v‖/R)^2/a^2 ≤ 1 by
        exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have ht : 125 ≤ lens := le_max_left _ _
      linarith only [mul_le_mul ht he (by positivity) lens_pos.le, show 0 < R^3 by positivity]
    have hv' := lens_volume o v hv
    by_cases hm : ‖v‖ ≤ 0.94*R
    · have he := half_lens hr h1 (le_of_not_ge hl)
      refine (mid_range (div_nonneg (norm_nonneg v) hr.le) ((div_le_iff₀ hr).mpr hm)).trans ?_
      rw [← mul_div_assoc]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left (show (2*R+‖v‖)*(R-‖v‖)^2 ≤
        4*packVolume.real (sectionLens y (o+v) (o-v) R) by linarith) lens_pos.le]
    · have he := full_lens hr h1 (le_of_not_ge hm)
      refine (top_range (div_nonneg (norm_nonneg v) hr.le) hlt).trans ?_
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left (show (2*R+‖v‖)*(R-‖v‖)^2 ≤
        2*packVolume.real (sectionLens y (o+v) (o-v) R) by linarith) lens_pos.le]
  · apply le_trans _ hn
    have ha : 0 < a := by norm_num [a]
    have hh := pow_le_pow_left₀ ha.le (le_of_not_gt hlt) 2
    rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
    exact hh

end Neumann.Endpoint.Pair
