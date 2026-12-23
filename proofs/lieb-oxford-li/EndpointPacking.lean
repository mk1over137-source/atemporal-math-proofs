module
-- mk1over137-source · ORCID https://orcid.org/0009-0008-0270-2045
public import Endpoint
public import PackNumericsFinal

@[expose] public section

/-!
# Effect of the proved packing factors on the scalar endpoint

The first two conclusions are unconditional numerical comparisons. The
third takes explicit analytic inequalities as hypotheses. No transfer to
general probability laws or unconditional global bound is claimed.
-/
noncomputable section
namespace Neumann.Endpoint

/-- Packing loss for the revised Neumann correction at the chosen numerical parameters. -/
def revisedFactor : ℝ := packF 2.415 2.51 0.013 0.08

theorem revisedFactor_nonneg : 0 ≤ revisedFactor := by
  have hk : 0 ≤ offset 2.51 2.415 := by linarith only [Example.new_interval.1]
  have hp := packP_nn hk (by norm_num : (0:ℝ) < 0.013) (by norm_num : (0.013:ℝ) ≤ 0.08)
    (by norm_num)
  have hl : 0 ≤ 1 + 3 * Real.log ((1+0.08)/(1-0.08)) := by
    linarith only [Example.log_band.1]
  exact mul_nonneg (mul_nonneg hp (by norm_num)) hl

theorem packing_endpoint_decrease :
    1138 / 10^17 < endpoint Example.previousFactor - endpoint revisedFactor :=
  endpoint_decrease Example.factor_upper.le Example.factor_lower.le

theorem packing_endpoint_upper : endpoint revisedFactor < 1.450792758613765506 :=
  endpoint_upper Example.factor_upper.le

/-- The two charge and two packing estimates and the screening estimate
are hypotheses, with Z denoting the normalized transport integral. -/
theorem conditional_packing_endpoint {A E I J L Z D : ℝ} (hI : 0 < I)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hscreen : D ≤ 9/10 * I - J/200 - L)
    (hcharge : Q*I - P*J ≤ A) (hgrad : E ≤ G*J)
    (hlo : w0*A - revisedFactor*E - T*Real.sqrt (A*E) ≤ Z)
    (hhi : Z ≤ A/(k0*u) + pair*L) :
    (D/I)*conversion < 1.450792758613765506 :=
  (conditional_endpoint hI hJ hL hA hE revisedFactor_nonneg hscreen hcharge hgrad hlo hhi).trans_lt
    packing_endpoint_upper


/-- A single interior value suffices for the lower estimate of the new loss. -/
theorem revisedFactor_lower : 516000 < revisedFactor := by
  have hp : 22064 ≤ packP (offset 2.51 2.415) 0.013 0.08 := by
    have h := packP_dominates (by norm_num : (0:ℝ) < 0.013)
      (by norm_num : (0.013:ℝ) ≤ 0.08) (by norm_num : (0.013:ℝ) < 0.0197)
      (offset 2.51 2.415)
    refine le_trans ?_ h
    rw [packWeight, ite_eq_left (by norm_num), min_eq_left (by norm_num), packCoeff,
      le_div_iff₀ (by norm_num)]
    linarith only [Example.new_interval.1]
  unfold revisedFactor packF
  have hn : 0 < 1 + 3 * Real.log ((1+0.08)/(1-0.08)) := by linarith only [Example.log_band.1]
  calc
    _ < 22064 * 2.51^3 * (1+3*0.1603426 : ℝ) := by norm_num
    _ ≤ _ := by
      gcongr
      exact Example.log_band.1.le

/-- The same polynomial grouping as for the revised coefficient, now centered
at 0.01975 and rounded upwards to k = 21.341 for the previous coefficient. -/
private theorem old_slack {v : ℝ} (hl : -0.00675 ≤ v) (hu : v ≤ 0.06025) :
    let t := v + 0.01975
    ((1-0.013)^3 - (1-t)^3) * packCoeff 21.341 t ≤ 22450 * t^3 := by
  have h₀ : 0 ≤ 4889799894370275100393/16384000000000000000000000 +
      (16586553575564558337/409600000000000000000)*v := by linarith
  have h₂ : 0 ≤ 1262765487224150956263/1024000000000000000 +
      (1433560991892835011/64000000000000)*v := by linarith
  have h₄ : 0 ≤ 735380629371/12800000000 + (105288549/8000000)*v - (96023/4000)*v^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ v+1) (by linarith : 0 ≤ 1-v)]
  dsimp only [packCoeff]
  linarith only [h₀, mul_nonneg (sq_nonneg v) h₂, mul_nonneg (show 0 ≤ v^4 by positivity) h₄]

theorem previousFactor_upper : Example.previousFactor < 526000 := by
  have hp : packP (Example.oldCost 2.51 2.415) 0.013 0.08 ≤ 22450 := by
    obtain ⟨t, ⟨hl,hu⟩, he, _⟩ := packP_attained (by norm_num : (0:ℝ) < 0.013)
      (by norm_num : (0.013:ℝ) ≤ 0.08) (Example.oldCost 2.51 2.415)
    rw [he]
    apply max_le
    · norm_num [packCoeff, Example.oldCost]
    have ht : 0 < t := by linarith
    have hh : 0 ≤ (1-0.013:ℝ)^3 - (1-t)^3 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) 3)
    have hc : packCoeff (Example.oldCost 2.51 2.415) t ≤ packCoeff 21.341 t := by
      unfold packCoeff
      gcongr
      linarith only [Example.old_interval.2]
    have hs := old_slack (v := t-0.01975) (by linarith) (by linarith)
    dsimp only at hs
    rw [sub_add_cancel] at hs
    rw [packPart, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hc hh).trans hs
  unfold Example.previousFactor
  have hn : 0 < 1 + 3 * Real.log ((1+0.08)/(1-0.08)) := by linarith only [Example.log_band.1]
  calc
    _ ≤ 22450 * 2.51^3 * (1+3*0.1603427 : ℝ) := by
      gcongr
      exact Example.log_band.2.le
    _ < _ := by norm_num

theorem packing_endpoint_lower : 1.450792758613761655 < endpoint revisedFactor := by
  have hd : delta 516000 < (65820524 : ℝ)/10^20 := by
    rw [delta, denom, max_eq_left]
    · norm_num [H,G,M,T,tau,p,P,Q,w0,step,s,z,u,ell,k0]
    · rw [pair, lens_eq]
      norm_num [a,ell,g,z,k0,u,H,G,M,T,tau,p,P,w0,step,s]
  have h : 1.450792758613761655 < (9/10 - 65820524 / 10^20) * conversion := by
    apply lt_of_pow_lt_pow_left₀ 3
    · exact mul_nonneg (by norm_num) conversion_pos.le
    rw [mul_pow, conversion_cube]
    linarith only [Real.pi_gt_d20]
  exact h.trans (mul_lt_mul_of_pos_right
    (sub_lt_sub_left ((delta_antitone revisedFactor_lower.le).trans_lt hd) (9/10)) conversion_pos)

theorem previous_endpoint_upper : endpoint Example.previousFactor < 1.450792758613780631 := by
  have hd : (64643377 : ℝ)/10^20 < delta 526000 := by
    rw [delta, denom_eq (by norm_num)]
    norm_num [H,G,M,T,tau,p,P,Q,w0,step,s,z,u,ell,k0]
  have h : (9/10 - 64643377 / 10^20) * conversion < 1.450792758613780631 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [mul_pow, conversion_cube]
    linarith only [Real.pi_lt_d20]
  exact (mul_lt_mul_of_pos_right
    (sub_lt_sub_left (hd.trans_le (delta_antitone previousFactor_upper.le)) (9/10))
    conversion_pos).trans h

theorem endpoint_interval :
    1.450792758613761655 < endpoint revisedFactor ∧
    endpoint revisedFactor < 1.450792758613765506 :=
  ⟨packing_endpoint_lower, packing_endpoint_upper⟩

theorem improvement_interval :
    1138 / 10^17 < endpoint Example.previousFactor - endpoint revisedFactor ∧
    endpoint Example.previousFactor - endpoint revisedFactor < 1898 / 10^17 := by
  exact ⟨packing_endpoint_decrease, by linarith only [previous_endpoint_upper, packing_endpoint_lower]⟩

end Neumann.Endpoint
