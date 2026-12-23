module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerBase

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Gradient ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-! Avoid singular endpoint derivatives by integrating cross estimates only
on compact intervals between two charge levels in (0,1). -/
local notation "J" => Ioo (0:ℝ) 1

/-- Part of the derivative inner product bound evaluated at the smaller charge. -/
def early (h : R3 → ℝ) (x : ℝ) := (1 - 29/100)*U h x + 4/25*E h x

/-- Part of the derivative inner product bound evaluated at the larger charge. -/
def late (h : R3 → ℝ) (x : ℝ) := 29/100*U h x

/-- Both terms of the derivative bound are continuous at interior charges. -/
theorem charges_cont (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h) :
    ContinuousOn (early h) J ∧ ContinuousOn (late h) J := by
  have hsub : J ⊆ Ioo 0 (raw.mass h) := Ioo_subset_Ioo le_rfl hm
  have hU : ContinuousOn (U h) J := fun x hx =>
    (U_deriv hh (hsub hx)).continuousAt.continuousWithinAt
  have hE : ContinuousOn (E h) J := by
    intro x hx
    have hp := hx.1
    have hc := (density_continuous hh).continuousAt (isOpen_Ioo.mem_nhds (hsub hx))
    have hu : ContinuousAt (fun s : ℝ => 4/3*s^(-(5/3):ℝ)) x := by
      fun_prop (disch := exact Or.inl hp.ne')
    have hd := hc.div hu (by positivity)
    refine (hd.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hp] with y hy
    change 0 < y at hy
    simp only [density,Pi.div_apply]
    exact mul_div_cancel_left₀ _ (by positivity)
  exact ⟨(continuousOn_const.mul hU).add (continuousOn_const.mul hE),continuousOn_const.mul hU⟩

/-- Both terms of the derivative bound are nonnegative at interior charges. -/
theorem charges_nonneg (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    (hs : s ∈ J) : 0 ≤ early h s ∧ 0 ≤ late h s := by
  obtain ⟨hu,he,_⟩ := moment_nonneg hh (show s ∈ Ioo 0 (raw.mass h) from ⟨hs.1,hs.2.trans_le hm⟩)
  exact ⟨add_nonneg (mul_nonneg (by norm_num) hu) (mul_nonneg (by norm_num) he),
    mul_nonneg (by norm_num) hu⟩

/-- Propagate an inequality along a closed interval using ordered derivatives. -/
theorem cov_compare {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (ha : f a ≤ g a)
    (hd : ∀ t ∈ Icc a b, ∃ p q, HasDerivAt f p t ∧ HasDerivAt g q t ∧ p ≤ q) :
    f b ≤ g b := by
  have H : ∀ x ∈ Icc a b, DifferentiableAt ℝ (g - f) x ∧ 0 ≤ deriv (g - f) x := by
    intro x hx
    obtain ⟨p,q,hp,hq,hle⟩ := hd x hx
    exact ⟨(hq.sub hp).differentiableAt, by rw [(hq.sub hp).deriv]; exact sub_nonneg.mpr hle⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (f:=g-f) (fun x hx => (H x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (H x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (H x (interior_subset hx)).2)
  exact sub_nonneg.mp ((sub_nonneg.mpr ha).trans
    (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab))

/-- Differentiate the integral with a variable upper charge inside the unit interval. -/
theorem charge_primitive {a b : ℝ} {P : ℝ → ℝ} (hc : ContinuousOn P J)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    HasDerivAt (fun t => ∫ x in a..t, P x) (P b) b := by
  have hsub : Icc a b ⊆ J := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have h : b ∈ J := ⟨ha.trans_le hab,hb⟩
  exact intervalIntegral.integral_hasDerivAt_right ((hc.mono hsub).intervalIntegrable_of_Icc hab)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ h) (hc.continuousAt (isOpen_Ioo.mem_nhds h))

/-- The Hilbert-space screening field has a derivative at every positive charge. -/
theorem field_deriv (hh : PositiveDensity h cap decay) (hp : 0 < s) :
    HasDerivAt (raw.Z h) (deriv (raw.Z h) s) s :=
  ((l7 hh).2.2.2.2.2.2.2.2.2.2.2.2 s hp).2.1.differentiableAt.hasDerivAt

/-- Bound the inner product of a field increment with the derivative at its upper endpoint. -/
theorem cov_inner (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    9/4 * inner ℝ (raw.Z h b - raw.Z h a) (deriv (raw.Z h) b) ≤
      (∫ x in a..b, early h x) + (b-a)*late h b := by
  apply cov_compare hab (f:=fun t => 9/4*inner ℝ (raw.Z h t - raw.Z h a) (deriv (raw.Z h) b))
    (g:=fun t => (∫ x in a..t, early h x) + (t-a)*late h b) (by simp)
  intro t ht
  have h1 := (((field_deriv hh (ha.trans_le ht.1)).sub_const (raw.Z h a)).inner ℝ
    (hasDerivAt_const t (deriv (raw.Z h) b))).const_mul (9/4)
  have h2 := (charge_primitive (charges_cont hh hm).1 ha ht.1 (ht.2.trans_lt hb)).add
    (((hasDerivAt_id' t).sub_const a).mul_const (late h b))
  refine ⟨_,_,h1,h2,?_⟩
  simp only [inner_zero_right,zero_add,one_mul]
  have h3 := field_cross hh (show t ∈ Ioo 0 (raw.mass h) from
    ⟨ha.trans_le ht.1, (ht.2.trans_lt hb).trans_le hm⟩)
    (show b ∈ Ioo 0 (raw.mass h) from ⟨ha.trans_le hab, hb.trans_le hm⟩) ht.2
  unfold early late
  linarith only [h3]

/-- Bound the squared field increment by weighting the two costs by distances to opposite
endpoints. -/
theorem cov_increment (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    9/8 * ‖raw.Z h b - raw.Z h a‖^2 ≤
      ∫ x in a..b, (b-x)*early h x + (x-a)*late h x := by
  obtain ⟨hp,hq⟩ := charges_cont hh hm
  let Y := fun x => (x-a)*(late h x - early h x)
  have hy : ContinuousOn Y J := (continuousOn_id.sub continuousOn_const).mul (hq.sub hp)
  have hsub : Icc a b ⊆ J := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have he : (∫ x in a..b, (b-x)*early h x + (x-a)*late h x) =
      (b-a)*(∫ x in a..b, early h x) + (∫ x in a..b, Y x) := by
    rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (((hp.mono hsub).intervalIntegrable_of_Icc hab).const_mul _)
          ((hy.mono hsub).intervalIntegrable_of_Icc hab)]
    apply intervalIntegral.integral_congr
    intro x _
    unfold Y
    ring
  rw [he]
  apply cov_compare hab (f:=fun t => 9/8 * ‖raw.Z h t - raw.Z h a‖^2)
    (g:=fun t => (t-a)*(∫ x in a..t, early h x) + (∫ x in a..t, Y x)) (by simp)
  intro t ht
  refine ⟨_,_,(((field_deriv hh (ha.trans_le ht.1)).sub_const (raw.Z h a)).norm_sq).const_mul _,
    (((hasDerivAt_id' t).sub_const a).mul
      (charge_primitive hp ha ht.1 (ht.2.trans_lt hb))).add
      (charge_primitive hy ha ht.1 (ht.2.trans_lt hb)),?_⟩
  unfold Y
  linarith only [cov_inner hh hm ha ht.1 (ht.2.trans_lt hb)]

end LiVariance
