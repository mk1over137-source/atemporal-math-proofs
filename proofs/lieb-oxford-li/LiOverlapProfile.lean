module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! Yong Li, Hexagon 2612.02335v1, §5. The uncut profile agrees with the
screening residual on 0 < q ≤ 1. We use volume mass q in that range. -/
open Set
noncomputable section
namespace Neumann.YongLi.Overlap

/-- One third of the difference between unit charge and charge `q`. -/
def gap (q : ℝ) := (1-q)/3

/-- Uncut screening profile in the charge variable. -/
def profile (q : ℝ) := 1 - 3/2*q^(1/3:ℝ) + q/2

/-- Negative derivative of the screening profile at positive charge. -/
def strength (q : ℝ) := ((q^(1/3:ℝ)) / q - 1) / 2

/-- For positive charge at most one, bound the profile below quadratically and its strength
below linearly in the gap. -/
lemma profile_bounds {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    3/2 * (gap q)^2 ≤ profile q ∧ gap q ≤ strength q := by
  let x : ℝ := q^(1/3:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hl : x ≤ 1 := Real.rpow_le_one hq.le hq1 (by norm_num)
  have he : x^3 = q := by
    unfold x
    rw [← Real.rpow_mul_natCast hq.le, show (1/3:ℝ) * (↑(3:ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  constructor
  · change 3/2 * ((1-q)/3)^2 ≤ 1 - 3/2*x + q/2
    rw [← he]
    have hb : 0 ≤ (1-x)^3*(x^3+3*x^2+6*x+5) := by
      have : 0 ≤ 1-x := by linarith
      positivity
    linarith only [hb]
  · change (1-q)/3 ≤ (x/q-1)/2
    rw [← he]
    field_simp
    linarith only [show 0 ≤ (1-x)^2*(2*x^3+4*x^2+6*x+3) by positivity]

/-- The screening profile vanishes at unit charge. -/
lemma profile_one : profile 1 = 0 := by norm_num [profile]

/-- Differentiate the screening profile along a charge curve. -/
lemma profile_deriv {Q : ℝ → ℝ} {q' u : ℝ} (hd : HasDerivAt Q q' u)
    (hp : 0 < Q u) : HasDerivAt (fun t => profile (Q t)) (-strength (Q u)*q') u := by
  have h := ((hasDerivAt_const u (1:ℝ)).sub
    ((hd.rpow_const (p := (1/3:ℝ)) (Or.inl hp.ne')).const_mul (3/2))).add
      (hd.div_const 2)
  rw [show -strength (Q u)*q' =
      0-3/2*(q'*(1/3)*(Q u)^(1/3-1:ℝ))+q'/2 by
        rw [Real.rpow_sub hp, Real.rpow_one, strength]; ring]
  exact h

/-- The square of the nonnegative shell mean and a shortfall penalty dominate three quarters of
the mean. -/
lemma square_gain {p : ℝ} (hp : 0 ≤ p) :
    3/4*p ≤ p^2 + 9/16*(max (1-p) 0)^2 := by
  rcases le_total p 1 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 1-p)]
    nlinarith only [sq_nonneg (5*p-3)]
  · rw [max_eq_right (by linarith : 1-p ≤ 0)]
    nlinarith

/-- The flux identity is kept pointwise, so only one FTC step is needed. -/
lemma energy_density {r u q g p v : ℝ}
    (hr : 0 < r) (hu : r ≤ u) (hq : 0 < q) (hq1 : q ≤ 1)
    (hv : gap q ≤ v) (hp : 0 ≤ p) :
    -((2*g*(-strength q*(3*u^2*p))*u-g^2)/u^2) +
      9/4*r^2*gap q^2*(3*u^2*p) ≤
    u^2*((-strength q*(3*u^2*p)*u-g)/u^2)^2 +
      (27/16*r^2*v^2)*(3*u^2*max (1-p) 0 ^ 2) := by
  have hu0 := hr.trans_le hu
  have hgap : 0 ≤ gap q := by unfold gap; linarith
  have hs := (profile_bounds hq hq1).2
  have h₀ := mul_le_mul_of_nonneg_left (square_gain hp)
    (show 0 ≤ 9*r^2*gap q^2*u^2 by positivity)
  have h₁ : 9*r^2*gap q^2*u^2*p^2 ≤ (strength q*(3*u^2*p))^2 := by
    rw [show (strength q*(3*u^2*p))^2 = 9*u^2*strength q^2*u^2*p^2 by ring]
    gcongr
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgap hv 2)
    (show 0 ≤ 27/16*r^2*(3*u^2*max (1-p) 0 ^ 2) by positivity)
  have he : u^2*((-strength q*(3*u^2*p)*u-g)/u^2)^2 =
      -((2*g*(-strength q*(3*u^2*p))*u-g^2)/u^2) +
        (strength q*(3*u^2*p))^2 := by field_simp; ring
  rw [he]
  linarith only [h₀,h₁,h₂]

end Neumann.YongLi.Overlap
