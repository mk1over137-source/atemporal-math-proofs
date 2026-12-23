module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateLaw

@[expose] public section

/-!
# Stability of the penalized density

A relative distortion of the gradient and Jacobian gives a relative
error in the density, uniformly in the original slope. This estimate
does not require an a priori bound on the Lipschitz constants of a
minimizing sequence.
-/

open Set MeasureTheory
noncomputable section
namespace Neumann

theorem plateLaw_nonneg (n : ℕ) {q : ℝ} (_hq : 0 ≤ q) : 0 ≤ plateLaw n q := by
  unfold plateLaw
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (plateH_nonneg q))

theorem plateSlope_le {q : ℝ} (hq : 0 ≤ q) : plateSlope q ≤ q := by
  rcases le_total q 1 with h|h
  · rw [plateSlope_zero h]
    exact hq
  have hc : Continuous (fun t : ℝ => expNegInvGlue (t-1)) :=
    (show ContDiff ℝ 1 expNegInvGlue from expNegInvGlue.contDiff).continuous.comp (continuous_id'.sub continuous_const)
  have hi := intervalIntegral.integral_mono_on h (hc.intervalIntegrable 1 q)
    (intervalIntegrable_const (c := (1:ℝ)) (μ := volume))
    (fun t _ => by simpa only [plateH_second] using (plateH_second_bounds t).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hi
  exact hi.trans (sub_le_self _ zero_le_one)

private theorem plateH_increment {p q : ℝ} (hq : 0 ≤ q) (h : q ≤ p) :
    plateH p - plateH q ≤ (p-q)*p := by
  have hc := plateSlope_smooth.continuous
  have hi := intervalIntegral.integral_mono_on h (hc.intervalIntegrable q p)
    (intervalIntegrable_const (c := p) (μ := volume))
    (fun _ ht => (plateSlope_mono ht.2).trans (plateSlope_le (hq.trans h)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  unfold plateH
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 1 p)
    (hc.intervalIntegrable 1 q)]
  exact hi

private theorem plateLaw_increment (n : ℕ) {q p ε : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) (h : p ≤ (1+2*ε)*q) :
    plateLaw n p ≤ (1+8*((n:ℝ)+2)*ε)*plateLaw n q := by
  let r := (1+2*ε)*q
  have hr : q ≤ r := by unfold r; nlinarith
  have hr' : r ≤ 2*q := by unfold r; nlinarith
  have hk : (r-q)*r ≤ 4*ε*q^2 := by
    have he := mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr hr)
    unfold r at *
    linarith only [he]
  have hi : plateH p ≤ plateH q + 4*ε*q^2 := by
    linarith only [plateH_mono h,plateH_increment hq hr,hk]
  have hj : p^2/2 ≤ q^2/2 + 4*ε*q^2 := by
    have h1 : r^2/2 - q^2/2 ≤ (r-q)*r := by nlinarith [sq_nonneg (r-q)]
    linarith only [pow_le_pow_left₀ hp h 2,h1,hk]
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  have hb : q^2 ≤ 2*plateLaw n q := by
    unfold plateLaw
    linarith only [mul_nonneg hn (plateH_nonneg q)]
  calc
    plateLaw n p ≤ (q^2/2 + 4*ε*q^2) + ((n:ℝ)+1)*(plateH q + 4*ε*q^2) :=
      add_le_add hj (mul_le_mul_of_nonneg_left hi hn)
    _ = plateLaw n q + 4*((n:ℝ)+2)*ε*q^2 := by unfold plateLaw; ring
    _ ≤ plateLaw n q + 4*((n:ℝ)+2)*ε*(2*plateLaw n q) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity)) _
    _ = _ := by ring

theorem plateLaw_distortion (n : ℕ) {q p ε J : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) (hJ : |J| ≤ 1+ε) (h : p ≤ (1+2*ε)*q) :
    |J| * plateLaw n p ≤ (1+32*((n:ℝ)+2)*ε)*plateLaw n q := by
  have hi := plateLaw_increment n hq hp hε hε' h
  have hd : (1+ε)*(1+8*((n:ℝ)+2)*ε) ≤ 1+32*((n:ℝ)+2)*ε := by
    have h1 := mul_le_mul_of_nonneg_right hε' (show 0 ≤ ((n:ℝ)+2)*ε by positivity)
    linarith only [h1,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε,hε]
  apply (mul_le_mul hJ hi (plateLaw_nonneg n hp) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (plateLaw_nonneg n hq)

end Neumann
