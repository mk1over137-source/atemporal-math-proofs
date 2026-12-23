module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import SharpGap
public import Manuscript

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b h : ℝ} {v w : V}

theorem poleSlope_pos (hb : 0 < b) (hbB : b < B) : 0 < poleSlope B b := by
  have hB := hb.trans hbB
  unfold poleSlope
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

theorem offset_deriv (hb : 0 < b) (hbB : b < B) :
    HasDerivAt (offset B) (4*poleSlope B b) b := by
  have hB := hb.trans hbB
  let t := b^2/B^2
  have ht : 0 < t := by unfold t; positivity
  have h1 : 0 < 1-t := by unfold t; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have h2 : 0 < 1+t := by positivity
  have hi := hasDerivAt_id' b
  have hd := (hi.pow 2).div_const (B^2)
  have hp := hd.const_add 1
  have hm := hd.const_sub 1
  have hx := ((((hd.div hm h1.ne').add (hd.div hp h2.ne')).add
    (hp.log h2.ne')).sub (hm.log h1.ne')).const_mul (2/B)
  have hu := hx.sub ((hasDerivAt_const b (1:ℝ)).div hi hb.ne')
  unfold offset correctionCost poleSlope
  convert! hu using 1
  norm_num
  change 0 < 1-b^2/B^2 at h1
  change 0 < 1+b^2/B^2 at h2
  generalize b^2/B^2 = u at h1 h2 ⊢
  rw [show 1-u^2 = (1-u)*(1+u) by ring]
  field_simp
  ring

/-- The signed background with the conical part removed. -/
def smoothPart (B : ℝ) (v w x : V) := regKernel B x v - regKernel B x w - 1/‖x-w‖

/-- Norm of the derivative of the smooth background at the first pole. -/
def fieldSize (B : ℝ) (v w : V) := ‖fderiv ℝ (smoothPart B v w) v‖

private theorem reg_joint (hv : ‖v‖ < B) (hw : ‖w‖ < B) :
    ContDiffAt ℝ 1 (fun p : V × V => regKernel B p.1 p.2) (v,w) := by
  have hB := (norm_nonneg _).trans_lt hv
  let j := fun p : V × V => ⟪p.1,p.2⟫_ℝ/B^2
  let k := fun p : V × V => ‖p.1‖ * ‖p.2‖/B^2
  let r := fun p : V × V => 1-2*j p+(k p)^2
  have hj (p) : |j p| ≤ k p := by
    unfold j k
    rw [abs_div, abs_of_nonneg (sq_nonneg B)]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
  have hk : k (v,w) < 1 := by
    dsimp [k]
    rw [div_lt_one (by positivity), sq]
    exact (mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hw hB)
  have hlt := (le_abs_self _).trans (hj (v,w))
  have hr : 0 < r (v,w) := by unfold r; nlinarith [sq_pos_of_pos (sub_pos.mpr hk)]
  have hj' : ContDiffAt ℝ 1 j (v,w) := by
    exact (ContDiffAt.inner ℝ contDiffAt_fst contDiffAt_snd).div_const _
  have hk' : ContDiffAt ℝ 1 (fun p => (k p)^2) (v,w) := by
    simp only [k, div_pow, mul_pow]
    exact ((contDiffAt_fst.norm_sq ℝ).mul (contDiffAt_snd.norm_sq ℝ)).div_const _
  have hr' : ContDiffAt ℝ 1 r (v,w) := by
    exact (contDiffAt_const.sub (contDiffAt_const.mul hj')).add hk'
  have hd := hr'.sqrt hr.ne'
  have hz := (contDiffAt_const.sub hj' |>.add hd).log
    (show (1:ℝ) - j (v,w) + Real.sqrt (r (v,w)) ≠ 0 by
      linarith [Real.sqrt_nonneg (r (v,w))])
  apply ContDiffAt.congr_of_eventuallyEq
    (f := fun p => (1 / Real.sqrt (r p) - 1 + Real.log 2 -
        Real.log (1-j p + Real.sqrt (r p))) / B)
  · exact ((((contDiffAt_const.div hd (Real.sqrt_pos.mpr hr).ne').sub
      contDiffAt_const).add contDiffAt_const).sub hz).div_const B
  · have hkc : Continuous k := by unfold k; fun_prop
    filter_upwards [hkc.continuousAt.eventually (gt_mem_nhds hk)] with p hp
    exact regValue_closed B (hj p) hp

theorem part_joint {x : V} (hv : ‖v‖ < B) (hw : ‖w‖ < B)
    (hx : ‖x‖ < B) (hne : x ≠ w) :
    ContDiffAt ℝ 1 (Function.uncurry (fun p : V × V => smoothPart B p.1 p.2)) ((v,w),x) := by
  have h1 := (reg_joint hx hv).comp ((v,w),x)
    (show ContDiffAt ℝ 1 (fun p : (V × V) × V => (p.2,p.1.1)) ((v,w),x) by fun_prop)
  have h2 := (reg_joint hx hw).comp ((v,w),x)
    (show ContDiffAt ℝ 1 (fun p : (V × V) × V => (p.2,p.1.2)) ((v,w),x) by fun_prop)
  have h3 : ContDiffAt ℝ 1 (fun p : (V × V) × V => p.2-p.1.2) ((v,w),x) := by fun_prop
  have hn := h3.norm ℝ (sub_ne_zero.mpr hne)
  exact (h1.sub h2).sub (contDiffAt_const.div hn (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

theorem fieldSize_continuous (hv : ‖v‖ < B) (hw : ‖w‖ < B) (hn : v ≠ w) :
    ContinuousAt (fun p : V × V => fieldSize B p.1 p.2) (v,w) := by
  apply ContinuousAt.norm
  exact ((part_joint hv hw hv hn).fderiv (g := Prod.fst) (m := 0)
    contDiffAt_fst (by norm_num)).continuousAt

private theorem symm_diag {K : V × V → ℝ} (hk : DifferentiableAt ℝ K (v,v))
    (hs : ∀ x y, K (x,y) = K (y,x)) :
    fderiv ℝ (fun x => K (x,x)) v = (2:ℝ) • fderiv ℝ (fun x => K (x,v)) v := by
  have i := hasFDerivAt_id (𝕜 := ℝ) v
  have c := hasFDerivAt_const (𝕜 := ℝ) v v
  have h := hk.hasFDerivAt
  have h1 := h.comp v (f := fun x => (id x,v)) (i.prodMk c)
  have h2 := h.comp v (f := fun x => (v,id x)) (c.prodMk i)
  have h0 := h.comp v (f := fun x => (id x,id x)) (i.prodMk i)
  have hx : (fun x => K (x,x)) = K ∘ (fun x => (id x,id x)) := rfl
  rw [hx,h0.fderiv,two_smul,show (fun x => K (x,v)) = K ∘ (fun x => (id x,v)) from rfl]
  nth_rw 2 [show K ∘ (fun x => (id x,v)) = K ∘ (fun x => (v,id x)) from funext (fun x => hs x v)]
  rw [h1.fderiv,h2.fderiv]
  ext y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, add_apply,
    ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem norm_differential (hv : ‖v‖ ≠ 0) :
    ‖fderiv ℝ (norm : V → ℝ) v‖ = 1 := by
  have hg := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (pow_ne_zero 2 hv))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hg
  change ‖fderiv ℝ (fun x : V => ‖x‖) v‖ = 1
  rw [hg.fderiv]
  have h : ‖innerSL ℝ v‖ = ‖v‖ := (InnerProductSpace.toDual ℝ V).norm_map v
  rw [two_smul ℕ, ← two_smul ℝ]
  simp only [norm_smul, h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (norm_nonneg _)]
  norm_num
  field_simp

private def diagKernel (B : ℝ) (p : V × V) := smoothPart B p.2 (-p.2) p.1

private theorem diag_symm (x y : V) : diagKernel B (x,y) = diagKernel B (y,x) := by
  simp only [diagKernel, smoothPart, regKernel, inner_neg_right, norm_neg, sub_neg_eq_add,
    real_inner_comm y x, mul_comm ‖y‖ ‖x‖, add_comm y x]

private theorem diag_value (hv : 0 < ‖v‖) (hvB : ‖v‖ < B) :
    2 * diagKernel B (v,v) = offset B ‖v‖ := by
  have hr := pair_correction_antipodal (hv.trans hvB) hvB (v := v) rfl
  have hd := opposite_dist (v := v) rfl
  rw [dist_eq_norm] at hd
  unfold offset
  rw [← hr]
  simp only [diagKernel, smoothPart, hd, regKernel, inner_neg_right, inner_neg_left,
    norm_neg, neg_neg]
  field_simp
  ring

/-- Symmetry differentiates the diagonal without a component calculation. -/
theorem fieldSize_antipodal (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ = b) :
    fieldSize B v (-v) = poleSlope B b := by
  have h0 : 0 < ‖v‖ := hv.symm ▸ hb
  have h1 : ‖v‖ < B := hv.trans_lt hbB
  have h2 : ‖-v‖ < B := by rwa [norm_neg]
  have hn : v ≠ -v := dist_pos.mp (by rw [opposite_dist hv]; positivity)
  have hk : DifferentiableAt ℝ (diagKernel B) (v,v) :=
    ((part_joint h1 h2 h1 hn).comp (v,v)
      (f := fun p : V × V => ((p.2,-p.2),p.1)) (by fun_prop)).differentiableAt (by norm_num)
  have hd := symm_diag hk (diag_symm (B := B))
  have he : (fun x => 2 * diagKernel B (x,x)) =ᶠ[𝓝 v] (offset B ∘ norm) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h0),
      continuous_norm.continuousAt.eventually (gt_mem_nhds h1)] with x hx hy
    exact diag_value hx hy
  have hg := (offset_deriv h0 h1).comp_hasFDerivAt v
    ((contDiffAt_norm ℝ (n := 1) (norm_ne_zero_iff.mp h0.ne')).differentiableAt
      (by norm_num)).hasFDerivAt
  have hu := he.fderiv_eq (𝕜 := ℝ)
  rw [hg.fderiv, hv] at hu
  change fderiv ℝ ((2:ℝ) • (fun x => diagKernel B (x,x))) v = _ at hu
  rw [fderiv_const_smul_field, Pi.smul_apply, hd] at hu
  have hp := congrArg norm hu
  simp only [norm_smul, norm_differential h0.ne', mul_one, Real.norm_eq_abs,
    abs_of_pos (poleSlope_pos hb hbB), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hp
  change 2 * (2 * fieldSize B v (-v)) = 4 * poleSlope B b at hp
  linarith

/-- Uniform over pairs. Closeness to the diameter forces closeness to
the same squared slope at both poles, with no prescribed direction. -/
theorem near_diameter_slopes (hb : 0 < b) (hbB : b < B) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ ∀ v w : V, ‖v‖ ≤ b → ‖w‖ ≤ b →
      2*b - δ < dist v w →
      2*(poleSlope B b)^2 - η < (fieldSize B v w)^2 + (fieldSize B w v)^2 := by
  let S := closedBall (0 : V) b ×ˢ closedBall (0 : V) b
  let U := {p : V × V | 2*(poleSlope B b)^2 - η <
    (fieldSize B p.1 p.2)^2 + (fieldSize B p.2 p.1)^2}
  let d := fun p : V × V => dist p.1 p.2
  have hnear (p : V × V) (hp : p ∈ S) (hd : 2*b ≤ d p) : p ∈ interior U := by
    rcases p with ⟨x,y⟩
    have hx := mem_closedBall_zero_iff.mp hp.1
    have hy := mem_closedBall_zero_iff.mp hp.2
    change 2*b ≤ dist x y at hd
    have hx' : ‖x‖ = b := by linarith [dist_le_norm_add_norm x y]
    have hy' : ‖y‖ = b := by linarith [dist_le_norm_add_norm x y]
    have hne := dist_pos.mp (show 0 < dist x y by linarith)
    have ht := parallelogram_law_with_norm ℝ x y
    rw [dist_eq_norm] at hd
    have hxy : x + y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (x+y)])
    have he : y = -x := eq_neg_of_add_eq_zero_left (by rw [add_comm,hxy])
    have hc := fieldSize_continuous (hx.trans_lt hbB) (hy.trans_lt hbB) hne
    have hc' := (fieldSize_continuous (hy.trans_lt hbB) (hx.trans_lt hbB)
      hne.symm).comp (f := Prod.swap) (x := (x,y)) continuous_swap.continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    apply (((hc.pow 2).add (hc'.pow 2)).eventually (lt_mem_nhds
      (a := 2*(poleSlope B b)^2 - η) ?_))
    change 2*(poleSlope B b)^2 - η < fieldSize B x y ^ 2 + fieldSize B y x ^ 2
    rw [he, fieldSize_antipodal hb hbB hx', show fieldSize B (-x) x = poleSlope B b by
      simpa using fieldSize_antipodal hb hbB (show ‖-x‖ = b by simpa using hx')]
    linarith
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsmall : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, 2*b - δ < d p → p ∈ U := by
    by_cases hh : (S \ interior U).Nonempty
    · obtain ⟨p,hp,hm⟩ := (hc.diff isOpen_interior).exists_isMaxOn hh
        (show Continuous d by unfold d; fun_prop).continuousOn
      have hpd : d p < 2*b := lt_of_not_ge fun h => hp.2 (hnear p hp.1 h)
      refine ⟨2*b-d p, by linarith, fun q hq hd => ?_⟩
      by_contra h
      have hl : d q ≤ d p := hm (show q ∈ S \ interior U from
        ⟨hq, fun hi => h (interior_subset hi)⟩)
      linarith
    · exact ⟨1,zero_lt_one,fun q hq _ => interior_subset
        (by_contra fun h => hh ⟨q,hq,h⟩)⟩
  obtain ⟨δ,hδ,hs⟩ := hsmall
  refine ⟨min δ (b/2), lt_min hδ (by positivity), (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro x y hx hy hd
  exact hs (x,y) ⟨mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr hy⟩
    ((sub_le_sub_left (min_le_left δ (b/2)) (2*b)).trans_lt hd)

end Neumann
