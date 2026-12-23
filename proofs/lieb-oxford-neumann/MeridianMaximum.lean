module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianBoundary

@[expose] public section

/-!
# The middle axis carries the largest stress potential

An interior maximum would force both stress components to vanish.
At the outer equator, the inward directional derivative is positive.
The arc comparisons and constancy on the axis then locate the maximum.
-/

open Metric Filter Set
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ
variable {B r t δ R c z a b : ℝ} {x : H}

namespace MeridianData
variable (D : MeridianData B r t δ)

theorem no_interior_max (hx : x ∈ meridianSet B r t δ) (hρ : 0 < x.1)
    (hB : meridianSq 0 x < B^2) (hr : δ^2 < meridianSq r x)
    (ht : δ^2 < meridianSq (-t) x) : ¬ IsMaxOn D.P (meridianSet B r t δ) x := by
  intro hm
  have hn : meridianSet B r t δ ∈ 𝓝 x := by
    have hn' : {y : H | 0 < y.1 ∧ meridianSq 0 y < B^2 ∧
        δ^2 < meridianSq r y ∧ δ^2 < meridianSq (-t) y} ∈ 𝓝 x :=
      ((isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt (meridianSq_continuous 0) continuous_const).inter
        ((isOpen_lt continuous_const (meridianSq_continuous r)).inter
        (isOpen_lt continuous_const (meridianSq_continuous (-t)))))).mem_nhds ⟨hρ,hB,hr,ht⟩
    exact mem_of_superset hn' fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  have hzero := (hm.isLocalMax hn).hasFDerivAt_eq_zero ((D.stress x hx).hasFDerivAt hn)
  have h₁ := DFunLike.congr_fun hzero ((1,0) : H)
  have h₂ := DFunLike.congr_fun hzero ((0,1) : H)
  simp only [meridianStress_apply, mul_one, mul_zero, add_zero, zero_add,
    zero_apply] at h₁ h₂
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hρ.ne')
  obtain ⟨hf,hs⟩ := D.strict x hx hρ hr ht
  rcases mul_eq_zero.mp h₂ with ha | hw
  · rcases mul_eq_zero.mp ha with ha | hu
    · have ha' := (mul_eq_zero.mp ha).resolve_left hρ.ne'
      rw [he,ha',zero_mul] at hf
      exact lt_irrefl _ hf
    · rw [hu,zero_pow (by decide : 2 ≠ 0),zero_add] at hs
      exact hs.ne he
  · rw [he,hw,zero_pow (by decide : 2 ≠ 0),mul_zero] at hf
    exact lt_irrefl _ hf

include D in
theorem equator_mem : (B,0) ∈ meridianSet B r t δ := by
  have h := D.outer_arc (show 0 ∈ Icc (0-B) (0+B) from
    ⟨by linarith [D.hB],by linarith [D.hB]⟩)
  simpa [meridianArc,Real.sqrt_sq D.hB.le] using h

theorem no_equator_max : ¬ IsMaxOn D.P (meridianSet B r t δ) (B,0) := by
  intro hm
  have hin : ((-1,0) : H) ∈ posTangentConeAt (meridianSet B r t δ) (B,0) := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    have hδB : δ < B := by linarith [D.hrB,D.hr]
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hδB))] with u hu hv
    change 0 < u at hu
    change u < B-δ at hv
    have hq := pow_le_pow_left₀ D.hδ.le (show δ ≤ B-u by linarith) 2
    rw [show (B,0) + u • ((-1,0) : H) = (B-u,0) by ext <;> simp [sub_eq_add_neg]]
    simp only [meridianSet,mem_ofPred_eq,meridianSq,sub_zero,zero_pow,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
    have h₀ : 0 ≤ B-u := by linarith [D.hδ]
    exact ⟨h₀,pow_le_pow_left₀ h₀ (sub_le_self _ hu.le) 2,
      hq.trans (le_add_of_nonneg_right (sq_nonneg _)),
      hq.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  have hsq : meridianSq 0 (B,0) = B^2 := by simp [meridianSq]
  have hclear := D.outer_clear hsq
  have hs := (D.strict _ D.equator_mem D.hB hclear.1 hclear.2).2
  have hu := D.outer _ D.equator_mem hsq
  simp only [zero_mul,add_zero] at hu
  rw [(mul_eq_zero.mp hu).resolve_left D.hB.ne',zero_pow (by decide : 2 ≠ 0),zero_add] at hs
  have hh := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos (D.stress _ D.equator_mem) hin
  simp only [meridianStress_apply, mul_neg_one, mul_zero, add_zero] at hh
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg D.hB (sub_neg.mpr hs))).not_ge hh

theorem equator_gt : max D.N D.S < D.P (B,0) := by
  have hB := D.hB
  have h₁ := D.outer_lt (right_mem_Icc.mpr (by linarith : 0-B ≤ 0+B)) (by linarith)
  have h₂ := D.outer_lt (left_mem_Icc.mpr (by linarith : 0-B ≤ 0+B)) (by linarith)
  rw [meridianArc_right,zero_add,D.north_axis (right_mem_Icc.mpr D.hrB.le)] at h₁
  rw [meridianArc_left,zero_sub,D.south_axis (left_mem_Icc.mpr (by linarith [D.htB]))] at h₂
  exact max_lt h₁ h₂

private theorem axis_bound (hz : (0,z) ∈ meridianSet B r t δ) :
    D.P (0,z) ≤ max D.M (D.P (B,0)) := by
  obtain ⟨_,hB,hr,ht⟩ := hz
  simp only [meridianSq,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_add,sub_zero] at hB hr ht
  rcases le_or_gt (r+δ) z with h | h
  · rw [D.north_axis ⟨h,le_of_sq_le_sq hB D.hB.le⟩]
    exact le_max_of_le_right (le_trans (le_max_left _ _) D.equator_gt.le)
  rcases le_or_gt z (-t-δ) with k | k
  · rw [D.south_axis ⟨neg_le.mpr (le_of_sq_le_sq (by simpa using hB) D.hB.le),k⟩]
    exact le_max_of_le_right (le_trans (le_max_right _ _) D.equator_gt.le)
  have h₁ : z ≤ r-δ := by
    by_contra! hn
    nlinarith only [hr, mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)]
  have h₂ : -t+δ ≤ z := by
    by_contra! hn
    nlinarith only [ht, mul_pos (sub_pos.mpr k) (sub_pos.mpr hn)]
  rw [D.middle_axis ⟨h₂,h₁⟩]
  exact le_max_left _ _

private theorem max_bound (hx : x ∈ meridianSet B r t δ)
    (hm : IsMaxOn D.P (meridianSet B r t δ) x) :
    D.P x ≤ max D.M (D.P (B,0)) := by
  rcases hx.1.eq_or_lt with h | hρ
  · have he : (0,x.2) = x := by rw [h]
    rw [← he]
    exact D.axis_bound (he.symm ▸ hx)
  rcases hx.2.1.eq_or_lt with h | hB
  · have he := meridianArc_param hρ.le h
    rw [← he]
    apply le_max_of_le_right
    by_cases hz : x.2 = 0
    · simp [hz,meridianArc,Real.sqrt_sq D.hB.le]
    exact (D.outer_lt (meridianArc_bounds D.hB.le h) hz).le
  rcases hx.2.2.1.eq_or_lt with h | hr
  · have hh := D.inner_le (Or.inl rfl) (meridianArc_bounds D.hδ.le h.symm)
    rw [meridianArc_param hρ.le h.symm] at hh
    exact hh.trans (max_le_max le_rfl ((le_max_left D.N D.S).trans D.equator_gt.le))
  rcases hx.2.2.2.eq_or_lt with h | ht
  · have hh := D.inner_le (Or.inr rfl) (meridianArc_bounds D.hδ.le h.symm)
    rw [meridianArc_param hρ.le h.symm,D.middle_eq,max_comm] at hh
    exact hh.trans (max_le_max le_rfl ((le_max_right D.N D.S).trans D.equator_gt.le))
  exact (D.no_interior_max hx hρ hB hr ht hm).elim

theorem middle_gt_equator : D.P (B,0) < D.M := by
  obtain ⟨x,hx,hm⟩ := (meridianSet_compact B r t δ D.hB).exists_isMaxOn
    ⟨_,D.equator_mem⟩ D.continuous
  by_contra! h
  have he := D.max_bound hx hm
  rw [max_eq_right h] at he
  exact D.no_equator_max (isMaxOn_iff.mpr fun y hy => (isMaxOn_iff.mp hm y hy).trans he)

/-- The middle value strictly exceeds both exterior axis values.
Only the specified stress and boundary identities enter the comparison. -/
theorem middle_gt : max D.N D.S < D.M :=
  D.equator_gt.trans D.middle_gt_equator

/-- Every point on the middle axis segment attains the global maximum. -/
theorem middle_max (hz : z ∈ Icc (-t+δ) (r-δ)) :
    IsMaxOn D.P (meridianSet B r t δ) (0,z) := by
  obtain ⟨x,hx,hm⟩ := (meridianSet_compact B r t δ D.hB).exists_isMaxOn
    ⟨_,D.equator_mem⟩ D.continuous
  have he := D.max_bound hx hm
  rw [max_eq_left D.middle_gt_equator.le] at he
  exact isMaxOn_iff.mpr fun y hy =>
    ((isMaxOn_iff.mp hm y hy).trans he).trans_eq (D.middle_axis hz).symm

end MeridianData
end Neumann
