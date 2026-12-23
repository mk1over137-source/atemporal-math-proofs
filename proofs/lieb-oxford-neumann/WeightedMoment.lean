-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedCharge
public import WeightedTiltBase

@[expose] public section

/-! # Controlling the low reaction by its dipole moment -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {s α β r t ε δ l c : ℝ} {e p q : Space n} {D : Domain n}
  {P : Profiles} {u : Space n → ℝ}

/-- Moment of the signed penalization forces against the regularized axial dipole. -/
def moment (D : Domain n) (P : Profiles) (l δ : ℝ) (p q e : Space n) (u : Space n → ℝ) : ℝ :=
  l * ∫ x, D.w x * reaction P p q u x * dipole δ p e x

/-- A negative dipole bound on the support of the low reaction gives a
positive cost term after testing by the signed reaction. -/
theorem NeumannEquation.dipole_bound (h : NeumannEquation D P l p q u) (hu : P.Good u)
    (hl : 0 ≤ l) (hδ : 0 < δ) (hc : 0 ≤ c) (hs : 0 < P.s)
    (hz : ∀ x, ‖x‖ < D.B → P.U ‖x - q‖ < u x → dipole δ p e x ≤ -c) :
    l * (∫ x, D.w x * max (P.L ‖x - p‖ - u x) 0 * dipole δ p e x) +
      c * (cost P D.w l p q u / P.s) ≤ moment D P l δ p q e u := by
  have h₁ := hu.1.continuous
  have h₂ := P.hU.continuous
  have h₃ := P.hL.continuous
  have hφ : Continuous (dipole δ p e) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun _ => pow_ne_zero _
      (ne_of_gt (lt_of_lt_of_le hδ (le_max_left ..))))
  have hi : Integrable (fun x => D.w x * max (u x - P.U ‖x - q‖) 0) :=
    weight_mul_continuous D.int D.off (by fun_prop)
  have hj : Integrable (fun x => D.w x * max (P.L ‖x - p‖ - u x) 0 * dipole δ p e x) := by
    simp_rw [mul_assoc]
    exact weight_mul_continuous D.int D.off (by fun_prop)
  have hk : Integrable (fun x => D.w x * reaction P p q u x * dipole δ p e x) := by
    simp_rw [mul_assoc]
    exact weight_mul_continuous D.int D.off ((reaction_cont P p q h₁).mul hφ)
  have hcost := (div_le_iff₀' hs).mpr (h.charge hu hl)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost hc)).trans ?_
  rw [moment, mul_left_comm c l, ← mul_add, ← integral_const_mul,
    ← integral_add hj (hi.const_mul c)]
  apply mul_le_mul_of_nonneg_left _ hl
  apply integral_mono (hj.add (hi.const_mul c)) hk
  intro x
  simp only [Pi.add_apply, reaction]
  rcases lt_or_ge ‖x‖ D.B with hx | hx
  · rcases lt_or_ge (P.U ‖x - q‖) (u x) with hU | hU
    · have hneg := mul_le_mul_of_nonneg_left (hz x hx hU)
        (mul_nonneg (D.nn x) (le_max_right (u x - P.U ‖x - q‖) 0))
      linarith only [hneg]
    simp [max_eq_right (sub_nonpos.mpr hU)]
  simp [D.off x hx]

/-- The violated upper collar lies strictly below the high center with
a uniform dipole bound, including when the collar is clipped by the ball. -/
theorem tilt_dipole_low (hα : 0 ≤ α) (hs : 0 ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hu : (tiltProfiles α β ε hα hs hε).Good u) (he : ‖e‖ = 1) (hr : r ∈ Icc 0 D.B)
    (hδ : 0 < δ) (hd : δ ≤ 2 * D.B) (hc : 0 ≤ c)
    (hg : β + (s + ε * α) + c * (2 * D.B) ^ n ≤ r + t) :
    ∀ x, ‖x‖ < D.B → (tiltProfiles α β ε hα hs hε).U ‖x - (-t) • e‖ < u x →
      dipole δ (r • e) e x ≤ -c := by
  intro x hx h
  have hs' : u x ≤ s + ε * α := (hu.2 x).2
  have hq : ‖x - (-t) • e‖ - β < u x :=
    lt_of_le_of_lt (le_max_right _ _) ((min_lt_iff.mp h).resolve_left hs'.not_gt)
  have hy := real_inner_le_norm (x - (-t) • e) e
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, mul_one] at hy
  have hp : max δ ‖x - r • e‖ ≤ 2 * D.B := by
    apply max_le hd
    apply (norm_sub_le _ _).trans
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.1, two_mul]
    exact add_le_add hx.le hr.2
  have hm := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left hδ.le) hp n) hc
  rw [dipole, div_le_iff₀ (by positivity), inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he]
  linarith only [hs', hq, hy, hg, hm]

end Weighted
