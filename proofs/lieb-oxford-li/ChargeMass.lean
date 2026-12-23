module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Analysis.Convex.Deriv
public import ChargeGradient

@[expose] public section

/-!
# First-derivative bound for the mass at one fixed charge

The comparison with the Euler curve uses concavity of B^(3/2) as in
Pálsson, arXiv:2612.12980v1, Lemma S9, step 1. In place of the subsequent
second difference, we use the tangent at u and the curvature inequality
from S4. This retains a linear dependence on the averaging deficit J.
-/

open MeasureTheory Set Filter
noncomputable section
namespace Neumann.Endpoint

/-- Difference between the Euler power law and the mass curve at charge `t`. -/
def chargeDefect (I : ℝ) (B : ℝ → ℝ) (t : ℝ) := I*t^(2/3:ℝ) - B t

/-- We can compare the deficit at s to the entire tail of the integral. -/
theorem charge_defect_mono {I : ℝ} {B : ℝ → ℝ}
    (hb : ∀ t, 0 < t → B t ∈ Ioc 0 (I*t^(2/3:ℝ)))
    (hc : ConcaveOn ℝ (Ici 0) (fun t => (B t)^(3/2:ℝ)))
    (hzero : (B 0)^(3/2:ℝ) = 0) :
    MonotoneOn (chargeDefect I B) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hxy' := (div_le_one hy).mpr hxy
  have hn : 0 ≤ x/y := by positivity
  have hf := hc.2 (mem_Ici.mpr hy.le) (mem_Ici.mpr (le_refl (0:ℝ)))
    hn (sub_nonneg.mpr hxy') (show x/y + (1-x/y) = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ x hy.ne'] at hf
  rw [hzero,mul_zero,add_zero] at hf
  have hd : x/y*(B y)^(3/2:ℝ) ≤ (B x)^(3/2:ℝ) := by linarith
  have he := Real.rpow_le_rpow (mul_nonneg hn (Real.rpow_nonneg (hb y hy).1.le _))
    hd (by norm_num : (0:ℝ) ≤ 2/3)
  rw [Real.mul_rpow hn (Real.rpow_nonneg (hb y hy).1.le _),
    ← Real.rpow_mul (hb y hy).1.le, ← Real.rpow_mul (hb x hx).1.le,
    show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one,Real.rpow_one] at he
  have hmul : (x/y)^(2/3:ℝ) * y^(2/3:ℝ) = x^(2/3:ℝ) := by
    rw [← Real.mul_rpow hn hy.le,div_mul_cancel₀ _ hy.ne']
  have hle := mul_le_of_le_one_left (sub_nonneg.mpr (hb y hy).2)
    (Real.rpow_le_one hn hxy' (by norm_num : (0:ℝ) ≤ 2/3))
  unfold chargeDefect
  linarith only [he,hle,congrArg (fun q => I*q) hmul]

/-- On the open unit interval the quadratic bulk weight dominates a linear tail. -/
theorem charge_weight_lower {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let b := (t^(-(2/3:ℝ))-1)/2
    (1-t)/2 ≤ 3/2 * (b + b^2) := by
  let x := t^(1/3:ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos ht.1 _
  have hc : x^3 = t := charge_root_cube ht.1.le
  have he : t^(-(2/3:ℝ)) = (x^2)⁻¹ := by
    rw [Real.rpow_neg ht.1.le,show (2/3:ℝ) = 1/3 * (2:ℕ) by norm_num,
      Real.rpow_mul_natCast ht.1.le]
  dsimp only
  rw [he,← hc]
  field_simp
  have h : 0 ≤ (x-1)^2*(4*x^5+8*x^4+12*x^3+9*x^2+6*x+3) := by positivity
  linarith only [h]

/-- A one-sided integral controls the gap to the Euler power function. -/
theorem charge_defect_tail {I J : ℝ} {B w : ℝ → ℝ}
    (hb : ∀ t, 0 < t → B t ∈ Ioc 0 (I*t^(2/3:ℝ)))
    (hc : ConcaveOn ℝ (Ici 0) (fun t => (B t)^(3/2:ℝ)))
    (hzero : (B 0)^(3/2:ℝ) = 0)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, (1-t)/2 ≤ w t)
    (hi : IntegrableOn (fun t => w t * chargeDefect I B t) (Ioo 0 1))
    (hj : (∫ t in Ioo (0:ℝ) 1, w t * chargeDefect I B t) = J) :
    (1-s)^2/4 * chargeDefect I B s ≤ J := by
  have hS := charge_u_mem.1.trans charge_s_mem.1
  have hsub : Ioo s 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hS.le le_rfl
  have hsmall : (∫ t in Ioo s 1, (1-t)/2 * chargeDefect I B s) ≤
      ∫ t in Ioo s 1, w t * chargeDefect I B t := by
    have hl : Continuous (fun t : ℝ => (1-t)/2 * chargeDefect I B s) := by fun_prop
    refine setIntegral_mono_on (hl.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hi.mono_set hsub) measurableSet_Ioo ?_
    intro t ht
    have htt := hsub ht
    have hnn := sub_nonneg.mpr (hb s hS).2
    exact mul_le_mul (hw t htt) (charge_defect_mono hb hc hzero hS htt.1 ht.1.le)
      hnn (le_trans (by linarith only [htt.2] : 0 ≤ (1-t)/2) (hw t htt))
  have hbig : (∫ t in Ioo s 1, w t * chargeDefect I B t) ≤
      ∫ t in Ioo (0:ℝ) 1, w t * chargeDefect I B t := by
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (le_trans (by linarith only [ht.2] : 0 ≤ (1-t)/2) (hw t ht))
      (sub_nonneg.mpr (hb t ht.1).2)
  have hres := hsmall.trans hbig
  have hlin : ∀ t ∈ uIcc s 1, HasDerivAt (fun y : ℝ => -(1-y)^2/4) ((1-t)/2) t := by
    intro t _
    exact ((((hasDerivAt_id t).const_sub 1).pow 2).neg.div_const 4).congr_deriv
      (by norm_num; ring)
  rw [hj,integral_mul_const,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le charge_s_mem.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hlin (by
      exact (show Continuous (fun x : ℝ => (1-x)/2) by fun_prop).intervalIntegrable _ _)] at hres
  linarith only [hres]

/-- This elementary tangent lower bound at the actual numerical s can be
verified without any decimal approximation to the cube root. -/
theorem charge_secant_constant :
    z^2 + step * (2/3) * (1+(1-s)/3) ≤ s^(2/3:ℝ) := by
  have hs := charge_u_mem.1.trans charge_s_mem.1
  have h3 : (s^(2/3:ℝ))^3 = s^2 := by
    rw [← Real.rpow_mul_natCast hs.le, show (2/3:ℝ)*(3:ℕ) = 2 by norm_num]
    norm_num
  have hc : (z^2 + step * (2/3) * (1+(1-s)/3))^3 ≤ s^2 := by
    norm_num [s,step,u,z]
  by_contra! h
  exact (hc.trans_eq h3.symm).not_gt (pow_lt_pow_left₀ h
    (Real.rpow_nonneg hs.le _) (by decide))

theorem charge_secant_bound {B : ℝ → ℝ} {I J : ℝ} (hI : 0 < I)
    (hc : ConcaveOn ℝ (Ioi 0) B) (hd : DifferentiableAt ℝ B u)
    (hb : B u ≤ I * u^(2/3:ℝ))
    (hj : (1-s)^2/4 * chargeDefect I B s ≤ J) :
    2/3 * I * (1+(1-s)/3) - 4*J/(step*(1-s)^2) ≤ deriv B u := by
  have hs := charge_u_mem.1.trans charge_s_mem.1
  have hsec := hc.slope_le_of_hasDerivAt (mem_Ioi.mpr charge_u_mem.1)
    (mem_Ioi.mpr hs) charge_s_mem.1 hd.hasDerivAt
  have he : s-u = step := by unfold s; ring
  rw [slope_def_field,he,div_le_iff₀ charge_step_pos] at hsec
  have hp := charge_step_pos
  have hpos := sub_pos.mpr charge_s_mem.2
  have htail : chargeDefect I B s ≤ 4*J/(1-s)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hj]
  rw [charge_upower] at hb
  apply le_of_mul_le_mul_right _ hp
  have he' : 4*J/(step*(1-s)^2) * step = 4*J/(1-s)^2 := by field_simp
  rw [sub_mul, he']
  unfold chargeDefect at htail
  linarith only [htail,hsec,hb,mul_le_mul_of_nonneg_left charge_secant_constant hI.le]

/-- The first-derivative comparison is uniform in J, including when the
secant lower bound is negative. -/
theorem charge_mass_bound {I J A : ℝ} {B w : ℝ → ℝ}
    (hI : 0 < I)
    (hb : ∀ t, 0 < t → B t ∈ Ioc 0 (I*t^(2/3:ℝ)))
    (hc : ConcaveOn ℝ (Ici 0) (fun t => (B t)^(3/2:ℝ)))
    (hzero : (B 0)^(3/2:ℝ) = 0)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, (1-t)/2 ≤ w t)
    (hi : IntegrableOn (fun t => w t * chargeDefect I B t) (Ioo 0 1))
    (hj : (∫ t in Ioo (0:ℝ) 1, w t * chargeDefect I B t) = J)
    (hd : ContDiffOn ℝ 2 B (Ioi 0))
    (hdd : ∀ t, 0 < t → deriv (deriv B) t ≤ 0)
    (hcurv : (deriv B u)^2 / B u ≤ 4/9 * A) :
    Q*I - P*J ≤ A := by
  have htail := charge_defect_tail hb hc hzero hw hi hj
  have hd' := hd.differentiableOn (by norm_num)
  have hbc : ConcaveOn ℝ (Ioi 0) B := by
    refine concaveOn_of_deriv2_nonpos (convex_Ioi _) hd.continuousOn (hd'.mono interior_subset)
      (((hd.deriv_of_isOpen isOpen_Ioi (m:=1) (by norm_num)).differentiableOn
        (by norm_num)).mono interior_subset) ?_
    intro t ht
    exact hdd t (interior_subset ht)
  have hbu := hb u charge_u_mem.1
  have hsec := charge_secant_bound hI hbc
    (hd'.differentiableAt (Ioi_mem_nhds charge_u_mem.1)) hbu.2 htail
  rw [div_le_iff₀ hbu.1] at hcurv
  have ha : 0 ≤ 4/9 * A := nonneg_of_mul_nonneg_left
    ((sq_nonneg _).trans hcurv) hbu.1
  have hub := hbu.2
  rw [charge_upower] at hub
  have hsq := hcurv.trans (mul_le_mul_of_nonneg_left hub ha)
  have hlin : 3*deriv B u - I ≤ z^2*A := by
    apply le_of_mul_le_mul_right _ hI
    linarith only [hsq, sq_nonneg (deriv B u - 2/3*I)]
  have hz := charge_z_pos
  have ht := charge_step_pos
  have hs := sub_pos.mpr charge_s_mem.2
  have hid : (Q*I - P*J)*z^2 =
      3*(2/3 * I * (1+(1-s)/3) - 4*J/(step*(1-s)^2)) - I := by
    unfold Q P
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
  rw [hid]
  linarith only [hlin,hsec]

end Neumann.Endpoint
