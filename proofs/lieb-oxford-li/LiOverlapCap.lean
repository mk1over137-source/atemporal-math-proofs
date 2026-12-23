module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import LiOverlapProfile

@[expose] public section

/-! Yong Li, Hexagon 2612.02335v1 §5. Reduction from the one-dimensional
energy estimate to an angular cap lower bound. The density parameters
Z₊, Z₋ and the raw excess mass are nonnegative. -/
open Set
noncomputable section
namespace Neumann.YongLi.Overlap

/-- One third of the positive part of the unit ball volume deficit at radius `β`. -/
def deficit (β : ℝ) := max (1-β^3) 0 / 3

/-- Correction for the positive and negative deviations and the excess mass. -/
def loss (a z d : ℝ) := min (1/3) (0.366*a + 4*min (3/4) d / 9) + 2*z^2

/-- Volume deficit remaining after the deviation and excess corrections. -/
def margin (β a z d : ℝ) := deficit β - loss a z d

/-- Positive margin forces the radius below one and makes both cutoffs in the loss inactive. -/
lemma cap_range {β a z d : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hm : 0 < margin β a z d) :
    β < 1 ∧ d < 3/4 ∧ z^2 < 1/6 ∧ 0 ≤ loss a z d ∧
    loss a z d = 0.366*a + 4*d/9 + 2*z^2 ∧ deficit β = (1-β^3)/3 := by
  have hf : 0 ≤ min (3/4) d := le_min (by norm_num) hd
  have hg : 0 ≤ min (1/3) (0.366*a + 4*min (3/4) d / 9) :=
    le_min (by norm_num) (by positivity)
  have hl : 0 ≤ loss a z d := by unfold loss; positivity
  have hl' : 2*z^2 ≤ loss a z d := by unfold loss; linarith
  unfold margin at hm
  have hs : 0 < 1-β^3 := by
    by_contra! h
    rw [deficit,max_eq_right h] at hm
    linarith
  have hb : β < 1 := by
    by_contra! h
    linarith [one_le_pow₀ h (n:=3)]
  have he : deficit β = (1-β^3)/3 := by rw [deficit, max_eq_left hs.le]
  have hlt : loss a z d < 1/3 := by linarith [pow_pos hβ 3]
  have he' : 0.366*a + 4*min (3/4) d / 9 < 1/3 := by
    by_contra! h
    rw [loss,min_eq_left h] at hlt
    nlinarith
  have he'' : d < 3/4 := by
    by_contra! h
    rw [min_eq_left h] at he'
    linarith
  refine ⟨hb, he'', by linarith, hl, ?_, he⟩
  rw [loss,min_eq_right he'.le,min_eq_right he''.le]

/-- In an active cap direction, the bisector radius `β/ξ` is at most one and the corrected
volume gap dominates the directional margin. -/
lemma cap_shift {β ξ a z d : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hm : 0 < margin β a z d) (hξ : 1-margin β a z d < ξ) (hξ1 : ξ ≤ 1) :
    0 < β/ξ ∧ β/ξ ≤ 1 ∧
    margin β a z d - 1 + ξ ≤ gap ((β/ξ)^3) - loss a z d := by
  obtain ⟨hb,_,_,hl,_,he⟩ := cap_range hβ ha hd hm
  have h1 : (1-β^3)/3 ≤ 1-β := by
    nlinarith [mul_nonneg (sq_nonneg (1-β)) (show 0 ≤ β + 2 by positivity)]
  have hbx : β < ξ := by unfold margin at hξ; linarith
  have hxp := hβ.trans hbx
  have hr := div_pos hβ hxp
  have hr1 : β/ξ ≤ 1 := (div_le_iff₀ hxp).mpr (by linarith)
  have h2 : 1 - ξ^3 ≤ 3*(1-ξ) := by
    nlinarith [mul_nonneg (sq_nonneg (1-ξ)) (show 0 ≤ ξ + 2 by positivity)]
  have h3 : (β/ξ)^3 * (1-ξ^3) ≤ 1*(1-ξ^3) :=
    mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr1)
      (sub_nonneg.mpr (pow_le_one₀ hxp.le hξ1))
  have h4 : (β/ξ)^3 * ξ^3 = β^3 := by rw [← mul_pow, div_mul_cancel₀ _ hxp.ne']
  refine ⟨hr,hr1,?_⟩
  rw [margin, he,gap]
  linarith only [h2,h3,h4]

/-- Combine the cubic and quartic contributions to obtain a lower bound uniform in the initial
radius. -/
lemma radius_scalar {r w X : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hX : 0 < X)
    (hw : X ≤ w) (hm : r^2 < 3/4 → gap (r^3) + 3*X ≤ 4*w) :
    3/4*X^3 ≤ r^2*w^3 + w^4/r := by
  have hw0 := hX.trans_le hw
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hw 3) (sq_nonneg r)
  rcases lt_or_ge (r^2) (3/4) with h|h
  · have h1 : gap (r^3)*X^3 ≤ w^4 := by
      have h2 := mul_le_mul_of_nonneg_right (hm h) (pow_nonneg hX.le 3)
      have h3 : 0 ≤ (w-X)^2*(w^2+2*w*X+3*X^2) := by positivity
      linarith only [h2,h3]
    have h2 : 3/4 ≤ r^2 + gap (r^3)/r := by
      unfold gap
      field_simp
      linarith only [hu,show 0 ≤ (r-3/5)^2*(8*r+48/5) by positivity]
    apply (mul_le_mul_of_nonneg_right h2 (pow_nonneg hX.le 3)).trans
    rw [add_mul, div_mul_eq_mul_div]
    exact add_le_add hc (div_le_div_of_nonneg_right h1 hr.le)
  · exact (mul_le_mul_of_nonneg_right h (pow_nonneg hX.le 3)).trans
      (hc.trans (le_add_of_nonneg_right (by positivity)))

/-- Use the upper bound on the initial charge to compare the radial energy estimate with the
cube of the corrected volume gap. -/
lemma radius_lower {r a z d q : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : loss a z d = 0.366*a + 4*d/9 + 2*z^2)
    (hq : q ≤ r^3 + Real.sqrt (6/5)*r^2*a + d)
    (hX : 0 < gap (r^3) - loss a z d) :
    27/16*(gap (r^3)-loss a z d)^3 ≤ 9/4*(r^2*gap q^2*(gap q-3/2*z^2) +
         gap q^4/r) := by
  let w := gap q-3/2*z^2
  have hc : Real.sqrt (6/5) / 3 ≤ 0.366 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6/5)]
  have hq' : gap (r^3) - 0.366*r^2*a - d/3 - 3/2*z^2 ≤ w := by
    unfold w gap
    linarith only [hq,mul_le_mul_of_nonneg_right hc (show 0 ≤ r^2*a by positivity)]
  have hw : gap (r^3)-loss a z d ≤ w := by
    rw [he]
    linarith only [hq',mul_le_mul_of_nonneg_right
      (show r^2 ≤ 1 by nlinarith) ha,hd,sq_nonneg z]
  have h0 : 0 < w := hX.trans_le hw
  have hv : w ≤ gap q := by unfold w; nlinarith
  have h := radius_scalar hr hu hX hw (by
    intro hh
    rw [he]
    linarith only [hq',mul_le_mul_of_nonneg_right hh.le ha])
  have h1 : r^2*w^3 ≤ r^2*gap q^2*w := by
    rw [pow_succ w 2, ← mul_assoc]
    gcongr
  have h2 : w^4/r ≤ gap q^4/r := by gcongr
  change _ ≤ 9/4*(r^2*gap q^2*w + gap q^4/r)
  linarith only [h,h1,h2]

end Neumann.YongLi.Overlap
