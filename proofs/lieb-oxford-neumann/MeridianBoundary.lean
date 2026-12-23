module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Meridian

@[expose] public section

/-!
# Values of the stress potential on boundary arcs

The mean value theorem is applied on the closed height interval of
an arc. Only the open arc requires a differentiable parametrization.
-/

open Metric Filter Set
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ
variable {B r t δ R c z a b : ℝ} {x : H}

private theorem arc_positive (hz : z ∈ Ioo (c-R) (c+R)) :
    0 < R^2 - (z-c)^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)]

theorem meridianArc_deriv (hz : z ∈ Ioo (c-R) (c+R)) :
    HasDerivAt (meridianArc c R) (-(z-c)/(meridianArc c R z).1, 1) z := by
  have h := (((((hasDerivAt_id' z).sub_const c).pow 2).const_sub (R^2)).sqrt
    (arc_positive hz).ne').prodMk (hasDerivAt_id' z)
  unfold meridianArc
  convert! h using 1
  simp only [Pi.pow_apply]
  congr 1
  ring

namespace MeridianData
variable (D : MeridianData B r t δ)

/-- Rate of change of the stress potential with height along the semicircle. -/
def arcRate (c R z : ℝ) : ℝ :=
  let p := meridianArc c R z
  (-(z-c)) * (D.F p - D.A p * D.W p ^ 2) + p.1 * D.A p * D.U p * D.W p

theorem arc_deriv (hm : MapsTo (meridianArc c R) (Icc (c-R) (c+R)) (meridianSet B r t δ))
    (hz : z ∈ Ioo (c-R) (c+R)) :
    HasDerivAt (D.P ∘ meridianArc c R) (D.arcRate c R z) z := by
  have he : ∀ᶠ y in 𝓝 z, meridianArc c R y ∈ meridianSet B r t δ := by
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with y hy using hm hy
  have h := (D.stress _ (hm (Ioo_subset_Icc_self hz))).comp_hasDerivAt z
    (meridianArc_deriv hz) he
  have hp : 0 < (meridianArc c R z).1 := Real.sqrt_pos.mpr (arc_positive hz)
  rw [meridianStress_apply] at h
  convert! h using 1
  unfold arcRate
  dsimp only
  field_simp

theorem inner_deriv (hc : c = r ∨ c = -t) (hz : z ∈ Ioo (c-δ) (c+δ)) :
    HasDerivAt (D.P ∘ meridianArc c δ) ((z-c) *
      (D.A (meridianArc c δ z) * (D.U (meridianArc c δ z)^2 + D.W (meridianArc c δ z)^2)
        - D.F (meridianArc c δ z))) z := by
  have h := D.inner c hc _ (D.inner_arc hc (Ioo_subset_Icc_self hz))
    (meridianArc_sq (Ioo_subset_Icc_self hz))
  change (meridianArc c δ z).1 * D.W _ = (z-c) * D.U _ at h
  convert! D.arc_deriv (D.inner_arc hc) hz using 1
  unfold arcRate
  dsimp only
  linear_combination -(D.A (meridianArc c δ z)*D.U (meridianArc c δ z))*h

theorem outer_deriv (hz : z ∈ Ioo (0-B) (0+B)) :
    HasDerivAt (D.P ∘ meridianArc 0 B) (-z * D.F (meridianArc 0 B z)) z := by
  have h := D.outer _ (D.outer_arc (Ioo_subset_Icc_self hz))
    (meridianArc_sq (Ioo_subset_Icc_self hz))
  change (meridianArc 0 B z).1 * D.U _ + z * D.W _ = 0 at h
  convert! D.arc_deriv D.outer_arc hz using 1
  unfold arcRate
  dsimp only
  linear_combination -(D.A (meridianArc 0 B z)*D.W (meridianArc 0 B z))*h

private theorem inner_diff (hc : c = r ∨ c = -t) (ha : c-δ ≤ a)
    (hb : b ≤ c+δ) (hab : a < b) :
    ∃ y ∈ Ioo a b, ∃ k : ℝ, 0 ≤ k ∧
      D.P (meridianArc c δ b) - D.P (meridianArc c δ a) = (y-c)*k := by
  have hm := D.inner_arc hc
  have hcont := D.continuous.comp (meridianArc_continuous c δ).continuousOn hm
  let g := fun y => D.A (meridianArc c δ y) *
    (D.U (meridianArc c δ y)^2 + D.W (meridianArc c δ y)^2) - D.F (meridianArc c δ y)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (D.P ∘ meridianArc c δ)
    (fun y => (y-c)*g y) hab (hcont.mono (Icc_subset_Icc ha hb))
    (fun _ h => D.inner_deriv hc (Ioo_subset_Ioo ha hb h))
  have hk : 0 ≤ g y :=
    sub_nonneg.mpr (D.energy _ (hm (Ioo_subset_Icc_self (Ioo_subset_Ioo ha hb hy))))
  refine ⟨y,hy,g y*(b-a),mul_nonneg hk (sub_nonneg.mpr hab.le),?_⟩
  rw [← mul_assoc]
  exact ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm

theorem inner_le (hc : c = r ∨ c = -t) (hz : z ∈ Icc (c-δ) (c+δ)) :
    D.P (meridianArc c δ z) ≤ max (D.P (0,c-δ)) (D.P (0,c+δ)) := by
  rcases hz.1.eq_or_lt with he | h₁
  · rw [← he, meridianArc_left]
    exact le_max_left _ _
  rcases hz.2.eq_or_lt with he | h₂
  · rw [he, meridianArc_right]
    exact le_max_right _ _
  rcases le_total z c with h | h
  · obtain ⟨y,hy,k,hk,he⟩ := D.inner_diff hc le_rfl h₂.le h₁
    rw [meridianArc_left] at he
    exact le_max_of_le_left (sub_nonpos.mp
      (he.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy.2.le.trans h)) hk)))
  · obtain ⟨y,hy,k,hk,he⟩ := D.inner_diff hc h₁.le le_rfl h₂
    rw [meridianArc_right] at he
    exact le_max_of_le_right (sub_nonneg.mp
      (he.ge.trans' (mul_nonneg (sub_nonneg.mpr (h.trans hy.1.le)) hk)))

private theorem outer_diff (ha : 0-B ≤ a) (hb : b ≤ 0+B) (hab : a < b) :
    ∃ y ∈ Ioo a b, ∃ k : ℝ, 0 < k ∧
      D.P (meridianArc 0 B b) - D.P (meridianArc 0 B a) = -y*k := by
  have hcont := D.continuous.comp (meridianArc_continuous 0 B).continuousOn D.outer_arc
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (D.P ∘ meridianArc 0 B)
    (fun y => -y * D.F (meridianArc 0 B y)) hab (hcont.mono (Icc_subset_Icc ha hb))
    (fun _ h => D.outer_deriv (Ioo_subset_Ioo ha hb h))
  have hi := Ioo_subset_Ioo ha hb hy
  have hp : 0 < (meridianArc 0 B y).1 := Real.sqrt_pos.mpr (arc_positive hi)
  have hclear := D.outer_clear (meridianArc_sq (Ioo_subset_Icc_self hi))
  have hk := (D.strict _ (D.outer_arc (Ioo_subset_Icc_self hi)) hp hclear.1 hclear.2).1
  refine ⟨y,hy,D.F (meridianArc 0 B y)*(b-a),mul_pos hk (sub_pos.mpr hab),?_⟩
  rw [← mul_assoc]
  exact ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm

theorem outer_lt (hz : z ∈ Icc (0-B) (0+B)) (hn : z ≠ 0) :
    D.P (meridianArc 0 B z) < D.P (B,0) := by
  have h0 : meridianArc 0 B 0 = (B,0) := by simp [meridianArc,Real.sqrt_sq D.hB.le]
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨y,hy,k,hk,he⟩ := D.outer_diff hz.1 (by linarith [D.hB]) h
    rw [h0] at he
    exact sub_pos.mp (he.symm ▸ mul_pos (neg_pos.mpr hy.2) hk)
  · obtain ⟨y,hy,k,hk,he⟩ := D.outer_diff (by linarith [D.hB]) hz.2 h
    rw [h0] at he
    exact sub_neg.mp (he.symm ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hy.1) hk)

private theorem axis_eq (hm : MapsTo (fun y => (0,y)) (Icc a b) (meridianSet B r t δ))
    (hz : z ∈ Icc a b) : D.P (0,z) = D.P (0,a) := by
  rcases hz.1.eq_or_lt with he | hl
  · rw [he]
  have hd (y : ℝ) (hy : y ∈ Ioo a z) :
      HasDerivAt (fun z => D.P (0,z)) 0 y := by
    have hy' : y ∈ Ioo a b := ⟨hy.1,hy.2.trans_le hz.2⟩
    have h := (D.stress _ (hm (Ioo_subset_Icc_self hy'))).comp_hasDerivAt y
      ((hasDerivAt_const y (0:ℝ)).prodMk (hasDerivAt_id' y))
      (by filter_upwards [Icc_mem_nhds hy'.1 hy'.2] with w hw using hm hw)
    simpa only [meridianStress_apply,Function.comp_def,zero_mul,add_zero] using h
  have hcont := D.continuous.comp (continuous_const.prodMk continuous_id').continuousOn hm
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope (fun y => D.P (0,y)) (fun _ => 0)
    hl (hcont.mono (Icc_subset_Icc le_rfl hz.2)) hd
  rw [eq_div_iff (sub_pos.mpr hl).ne',zero_mul] at he
  exact sub_eq_zero.mp he.symm

theorem north_axis (hz : z ∈ Icc (r+δ) B) : D.P (0,z) = D.N := by
  apply D.axis_eq _ hz
  intro y hy
  simp only [meridianSet,mem_ofPred_eq,meridianSq,sub_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
  exact ⟨le_rfl,pow_le_pow_left₀ ((add_nonneg D.hr D.hδ.le).trans hy.1) hy.2 2,
    pow_le_pow_left₀ D.hδ.le (by linarith [hy.1]) 2,
    pow_le_pow_left₀ D.hδ.le (by linarith [hy.1,D.hr,D.ht]) 2⟩

private theorem middle_axis_lower (hz : z ∈ Icc (-t+δ) (r-δ)) :
    D.P (0,z) = D.P (0,-t+δ) := by
  apply D.axis_eq _ hz
  intro y hy
  simp only [meridianSet,mem_ofPred_eq,meridianSq,sub_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
  refine ⟨le_rfl,?_,?_,pow_le_pow_left₀ D.hδ.le (by linarith [hy.1]) 2⟩
  · nlinarith only [mul_nonneg (show 0 ≤ B-y by linarith [D.hrB,D.hδ,hy.2])
      (show 0 ≤ B+y by linarith [D.htB,D.hδ,hy.1])]
  · nlinarith only [pow_le_pow_left₀ D.hδ.le (show δ ≤ r-y by linarith [hy.2]) 2]

theorem middle_eq : D.P (0,-t+δ) = D.M :=
  (D.middle_axis_lower (right_mem_Icc.mpr (by linarith [D.hsep]))).symm

theorem middle_axis (hz : z ∈ Icc (-t+δ) (r-δ)) : D.P (0,z) = D.M :=
  (D.middle_axis_lower hz).trans D.middle_eq

private theorem south_axis_lower (hz : z ∈ Icc (-B) (-t-δ)) :
    D.P (0,z) = D.P (0,-B) := by
  apply D.axis_eq _ hz
  intro y hy
  simp only [meridianSet,mem_ofPred_eq,meridianSq,sub_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
  refine ⟨le_rfl,?_,?_,?_⟩
  · nlinarith only [pow_le_pow_left₀ (show 0 ≤ -y by linarith [D.ht,D.hδ,hy.2])
      (show -y ≤ B by linarith [hy.1]) 2]
  · nlinarith only [pow_le_pow_left₀ D.hδ.le (show δ ≤ r-y by linarith [D.hr,D.ht,hy.2]) 2]
  · nlinarith only [pow_le_pow_left₀ D.hδ.le (show δ ≤ -t-y by linarith [hy.2]) 2]

theorem south_axis (hz : z ∈ Icc (-B) (-t-δ)) : D.P (0,z) = D.S :=
  (D.south_axis_lower hz).trans
    (D.south_axis_lower (right_mem_Icc.mpr (by linarith [D.htB]))).symm

end MeridianData
end Neumann
