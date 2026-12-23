module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import LiMassIntegral

@[expose] public section

/-! The monotonicity assertions in Yong Li, Hexagon 2612.02335v1, Appendix B,
proved by differentiating the exact cap formula inside the lens regime. -/
open Set Real MeasureTheory
noncomputable section
namespace LiMass.Grid

/-- Rational expression for the cap fraction before saturation. -/
def lens (t a : ℝ) : ℝ :=
  (t*B-2)^2 * (4 + 4*t*B - 3*(t*(B-2*a))^2) / (32*(a*t)^3)

/-- Derivative of the lens expression in the first variable on the positive quadrant. -/
def dt (t a : ℝ) : ℝ :=
  3*((t*B)^2-4)*(4-(t*(B-2*a))^2)/(32*a^3*t^4)

/-- Derivative of the lens expression in the second variable on the positive quadrant. -/
def da (t a : ℝ) : ℝ :=
  3*(t*B-2)^2*(t*(B-2*a)-2)*(2*t*B+t*(B-2*a)+2)/(32*a^4*t^3)

/-- Verify the derivative in the first variable with the second held fixed. -/
theorem lens_t {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun r => lens r a) (dt t a) t := by
  have hr := hasDerivAt_id' t
  have h₁ := ((hr.mul_const B).sub_const 2).pow 2
  have h₂ := (((hr.const_mul 4).mul_const B).const_add 4).sub
    (((hr.mul_const (B-2*a)).pow 2).const_mul 3)
  have h₃ := ((hr.const_mul a).pow 3).const_mul 32
  convert (h₁.mul h₂).div h₃ (by simp only [Pi.pow_apply]; positivity) using 1
  all_goals try rfl
  simp only [dt,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

/-- Verify the derivative in the second variable with the first held fixed. -/
theorem lens_a {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (lens t) (da t a) a := by
  have hr := hasDerivAt_id' a
  have h₁ := ((((hr.const_mul 2).const_sub B).const_mul t).pow 2).const_mul 3
  have h₂ := (h₁.const_sub (4+4*t*B)).const_mul ((t*B-2)^2)
  have h₃ := ((hr.mul_const t).pow 3).const_mul 32
  convert h₂.div h₃ (by simp only [Pi.pow_apply]; positivity) using 1
  all_goals try rfl
  simp only [da,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

/-- The cap fraction lies between zero and one on the stated range. -/
theorem cap_bounds {t a : ℝ} (ht : 2/B ≤ t) (ha : 0 < a) (h : a ≤ 4/7) :
    0 ≤ cap t a ∧ cap t a ≤ 1 := by
  have hp : 0 < B := by norm_num [B]
  have ht0 : 0 < t := (div_pos (by norm_num) hp).trans_le ht
  have hs := (div_le_iff₀ hp).mp ht
  have hd : 0 ≤ t*(B-2*a) := mul_nonneg ht0.le (by unfold B; linarith)
  unfold cap
  split
  · norm_num
  next hc =>
    have hs' : 4 ≤ (t*B)^2 := by nlinarith
    have hd' : (t*(B-2*a))^2 ≤ 4 := by nlinarith
    have hm : 0 ≤ 4+4*t*B-3*(t*(B-2*a))^2 := by linarith
    refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    have hh := mul_nonneg (sq_nonneg (t*(B-2*a)-2))
      (show 0 ≤ 3*(t*B)^2-4*(t*(B-2*a))-4 by linarith)
    linarith only [hh]

/-- Compare the full cap, including saturation, with its lower rectangular corner value. -/
theorem cap_order : CapOrder := by
  intro t θ α b ht htθ _ hα hαb hb
  have hb0 : 0 < b := by linarith
  have hα0 : 0 < α := by linarith
  have hp : 0 < B := by norm_num [B]
  have ht0 : 0 < t := (div_pos (by norm_num) hp).trans_le ht
  have hθ0 := ht0.trans_le htθ
  obtain ⟨hn,hu⟩ := cap_bounds ht hb0 hb
  refine ⟨hn,?_⟩
  by_cases hc : 2 ≤ θ*(B-2*α)
  · simpa only [cap,ite_eq_left hc] using hu
  have hθb : θ*(B-2*b) < 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hθ0.le) (lt_of_not_ge hc)
  have hb' : 0 < B-2*b := by unfold B; linarith
  have htb := (mul_le_mul_of_nonneg_right htθ hb'.le).trans_lt hθb
  simp only [cap, ite_eq_right htb.not_ge, ite_eq_right hc]
  change lens t b ≤ lens θ α
  have ht' : MonotoneOn (fun r => lens r b) (Icc t θ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => dt r b) (convex_Icc _ _)
    · exact fun r hr => (lens_t (ht0.trans_le hr.1) hb0).continuousAt.continuousWithinAt
    · exact fun r hr => (lens_t (ht0.trans_le (interior_subset hr).1) hb0).hasDerivWithinAt
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := interior_subset hr
    have hr0 := ht0.trans_le hr₁
    have hs := (div_le_iff₀ hp).mp (ht.trans hr₁)
    have hu' := (mul_le_mul_of_nonneg_right hr₂ hb'.le).trans_lt hθb
    have hn' : 0 ≤ r*B := by positivity
    have ha : 0 ≤ (r*B)^2 - 4 := by nlinarith
    have hd : 0 ≤ r*(B-2*b) := by positivity
    have he : 0 ≤ 4-(r*(B-2*b))^2 := by nlinarith
    unfold dt
    positivity
  have ha' : AntitoneOn (lens θ) (Icc α b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := da θ) (convex_Icc _ _)
    · exact fun r hr => (lens_a hθ0 (hα0.trans_le hr.1)).continuousAt.continuousWithinAt
    · exact fun r hr => (lens_a hθ0 (hα0.trans_le (interior_subset hr).1)).hasDerivWithinAt
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := interior_subset hr
    have hr0 := hα0.trans_le hr₁
    have hd : 0 < B - 2*r := by linarith only [hr₂,hb']
    have he : θ*(B-2*r) ≤ θ*(B-2*α) := mul_le_mul_of_nonneg_left (by linarith) hθ0.le
    unfold da
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity))
      (by positivity)
  exact (ht' (left_mem_Icc.mpr htθ) (right_mem_Icc.mpr htθ) htθ).trans
    (ha' (left_mem_Icc.mpr hαb) (right_mem_Icc.mpr hαb) hαb)

/-- Li's lower bound on the retained interval for any integrable
majorant H of all admissible pointwise trials. -/
theorem integral_bound {z : ℝ} {H : ℝ → ℝ → ℝ} (hz : 0 ≤ z)
    (h : ∀ θ ∈ Icc (2/B) 1, ∀ α ∈ Icc (9/50:ℝ) (4/7), ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
         factor θ α * trial θ α l z ≤ H θ α)
    (hi : ∀ θ ∈ Icc (2/B) 1, IntervalIntegrable (H θ) volume (9/50) (4/7))
    (ho : IntervalIntegrable (fun θ => ∫ α in (9/50:ℝ)..4/7, H θ α) volume (2/B) 1) :
    (1/10^6:ℝ)*max (15.25 - 54*z) 0 ≤ ∫ θ in (2/B)..1, ∫ α in (9/50:ℝ)..4/7, H θ α := by
  obtain ⟨hn,v,hv,hs⟩ := dominance hz cap_order h hi ho
  exact certified hz hn v hv hs

end LiMass.Grid
