module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Endpoint

@[expose] public section

/-!
# The gradient coefficient in §1 of the 14 December proposal

Pálsson, arXiv:2612.12980v1, Lemmas S4–S6 give control by a weighted
integral of the curvature v. Here we evaluate the credit usable at the
particular charge u = z³ and prove the resulting estimate with G = 6z²/M.
-/

open MeasureTheory Set Filter
noncomputable section
namespace Neumann.Endpoint

/-- Weight of the curvature integral used to control the gradient at the chosen charge. -/
def chargeW (t : ℝ) : ℝ :=
  let x := t ^ (1 / 3 : ℝ)
  (6/5)*x - (9/4)*x^2 + (3/2)*x^4 - (9/20)*x^6

theorem charge_z_pos : 0 < z := by norm_num [z]
theorem charge_u_mem : u ∈ Ioo (0:ℝ) 1 := by norm_num [u,z]
theorem charge_step_pos : 0 < step := by norm_num [step,u,z]
theorem charge_s_mem : s ∈ Ioo u 1 := by norm_num [s,step,u,z]

theorem charge_root_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1/3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem charge_upower : u ^ (2/3 : ℝ) = z^2 := by
  rw [u, ← Real.rpow_natCast_mul charge_z_pos.le, show (3:ℕ) * (2/3 : ℝ) = 2 by norm_num]
  norm_num

theorem chargeW_continuous : Continuous chargeW := by
  unfold chargeW
  fun_prop (disch := norm_num)

theorem chargeW_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ chargeW t := by
  let x := t ^ (1/3:ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg ht.1.le _
  have h1 : x ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
  have hpos : 0 ≤ 3*x*(1-x)^3*(8+9*x+3*x^2)/20 := by
    have : 0 ≤ 1-x := by linarith
    positivity
  change 0 ≤ 6/5*x - 9/4*x^2 + 3/2*x^4 - 9/20*x^6
  linarith only [hpos]

/-- Change the charge variable by t = x³. The singular endpoint poses no
problem since the weight times t^(2/3) is continuous there. -/
theorem charge_credit :
    (∫ t in Ioo (0:ℝ) u, chargeW t * t^(2/3:ℝ)) = M := by
  let g₁ : ℝ → ℝ := fun t => chargeW t * t^(2/3:ℝ)
  let D : ℝ → ℝ := fun x => 9/20*(8*x^6/6 - 15*x^7/7 + 10*x^9/9 - 3*x^11/11)
  have hchg := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=z)
    (f := fun x : ℝ => x^3) (f' := fun x => 3*x^2) (g:=g₁)
    (fun x _ => by simpa using hasDerivAt_pow 3 x)
    (by fun_prop) (chargeW_continuous.mul <| by fun_prop (disch := norm_num))
  have hdx : ∀ x ∈ uIcc (0:ℝ) z, HasDerivAt D
      ((g₁ ∘ fun y : ℝ => y^3) x * (3*x^2)) x := by
    intro x hx
    rw [uIcc_of_le charge_z_pos.le] at hx
    have hroot : (x^3)^(1/3:ℝ) = x := by
      rw [← Real.rpow_natCast_mul hx.1]; norm_num
    have hsquare : (x^3)^(2/3:ℝ) = x^2 := by
      rw [← Real.rpow_natCast_mul hx.1, show (3:ℕ) * (2/3:ℝ) = 2 by norm_num]
      norm_num
    dsimp only [D,Function.comp_apply,g₁,chargeW]
    rw [hroot, hsquare]
    have h₁ := ((hasDerivAt_pow 6 x).const_mul 8).div_const 6
    have h₂ := ((hasDerivAt_pow 7 x).const_mul 15).div_const 7
    have h₃ := ((hasDerivAt_pow 9 x).const_mul 10).div_const 9
    have h₄ := ((hasDerivAt_pow 11 x).const_mul 3).div_const 11
    apply ((((h₁.sub h₂).add h₃).sub h₄).const_mul (9/20:ℝ)).congr_deriv
    norm_num
    ring
  have hc : Continuous (fun x => (g₁ ∘ fun y : ℝ => y^3) x * (3*x^2)) := by
    have hg : Continuous g₁ := chargeW_continuous.mul <| by fun_prop (disch := norm_num)
    fun_prop
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hdx (hc.intervalIntegrable _ _)
  rw [hchg] at hval
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le charge_u_mem.1.le]
  simpa [g₁,D,M,u] using hval

/-- The antitone ratio from S5 may be tested directly at the chosen
charge. No loss from a discretization of charge levels is needed. -/
theorem charge_gradient_bound {v : ℝ → ℝ} {E J : ℝ}
    (hm : AntitoneOn (fun t => v t / t^(2/3:ℝ)) (Ioc 0 1))
    (hn : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ v t / t^(2/3:ℝ))
    (hi : IntegrableOn (fun t => chargeW t * v t) (Ioo 0 1))
    (hj : 3/8 * (∫ t in Ioo (0:ℝ) 1, chargeW t * v t) ≤ J)
    (he : 4/9 * E ≤ v u) : E ≤ G*J := by
  have hsub : Ioo (0:ℝ) u ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl charge_u_mem.2.le
  have htop : (∫ t in Ioo (0:ℝ) u, chargeW t * v t) ≤
      ∫ t in Ioo (0:ℝ) 1, chargeW t * v t := by
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : 0 < t^(2/3:ℝ) := Real.rpow_pos_of_pos ht.1 _
    have hvt := (le_div_iff₀ ht').mp (hn t ⟨ht.1,ht.2.le⟩)
    exact mul_nonneg (chargeW_nonneg ht) (by simpa using hvt)
  have hlow : (∫ t in Ioo (0:ℝ) u, chargeW t * t^(2/3:ℝ) * (v u/z^2)) ≤
      ∫ t in Ioo (0:ℝ) u, chargeW t * v t := by
    have hc : Continuous (fun t => chargeW t * t^(2/3:ℝ) * (v u/z^2)) :=
      (chargeW_continuous.mul (by fun_prop (disch := norm_num))).mul continuous_const
    refine setIntegral_mono_on (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hi.mono_set hsub) measurableSet_Ioo ?_
    intro t ht
    have ht' := hsub ht
    have h := hm (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1,ht'.2.le⟩)
      ⟨charge_u_mem.1,charge_u_mem.2.le⟩ ht.2.le
    dsimp at h
    rw [charge_upower, le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)] at h
    rw [mul_assoc,mul_comm (t^(2/3:ℝ))]
    exact mul_le_mul_of_nonneg_left h (chargeW_nonneg ht')
  rw [integral_mul_const,charge_credit] at hlow
  have hsum := (mul_le_mul_of_nonneg_left (hlow.trans htop) (by norm_num : (0:ℝ) ≤ 3/8)).trans hj
  have hp : 0 < M := by norm_num [M,z]
  have hz := charge_z_pos
  rw [G, div_mul_eq_mul_div, le_div_iff₀ hp]
  field_simp at hsum
  nlinarith only [hsum, mul_le_mul_of_nonneg_right he hp.le]

end Neumann.Endpoint
