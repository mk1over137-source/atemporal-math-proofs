module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportBase

@[expose] public section

/-!
# The compactly supported radial transport profile

Bounding the coefficient inside and outside the unit radius controls the field up
to its outer cutoff.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Mass and radial multiplier for the divergence field.
The argument is the distance to the site divided by its outer radius R. -/
def mass (d : ℝ) := 2*d^3/5

/-- Radial multiplier with transitions at the unit radius and the outer scale `d`. -/
def coeff (d t : ℝ) :=
  1/3 - (min t d)^2 * (5*d^2)⁻¹ - (mass d / 3) * ((max (min t d) 1)^3)⁻¹

/-- Radial vector field about `x` with distance measured in units of `R`. -/
def field (x : V) (R d : ℝ) (y : V) := coeff d (‖y-x‖/R) • (y-x)

variable {d t R : ℝ} {x y : V}

lemma coeff_zero (hd : 1 < d) (ht : d ≤ t) : coeff d t = 0 := by
  have hd' : 0 < d := by linarith
  unfold coeff mass
  rw [min_eq_right ht, max_eq_left hd.le]
  field_simp
  ring

lemma coeff_small (hl : 1.29 ≤ d) (hu : d ≤ 1.411) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |coeff d t| ≤ 1/5 := by
  have hd : 0 < d := by linarith
  have h₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 1.29 by norm_num) hl 3
  have h₂ := pow_le_pow_left₀ hd.le hu 3
  have h₃ : t^2*(5*d^2)⁻¹ ≤ 0.13 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (d-1.29)]
  have h₄ : 0 ≤ t^2*(5*d^2)⁻¹ := by positivity
  unfold coeff mass
  rw [min_eq_left (by linarith : t ≤ d), max_eq_right ht', one_pow,inv_one,mul_one]
  exact abs_le.mpr ⟨by linarith only [h₂,h₃], by linarith only [h₁,h₄]⟩

lemma coeff_large (hl : 1.29 ≤ d) (hu : d ≤ 1.411) (ht : 1 ≤ t) (ht' : t ≤ d) :
    -(1/5) ≤ t^3*coeff d t ∧ t^3*coeff d t ≤ 0 := by
  have hd : 0 < d := by linarith
  have ht0 : 0 < t := by linarith
  have hsmall := (abs_le.mp (coeff_small hl hu zero_le_one le_rfl)).1
  have hmono : coeff d 1 ≤ t^3*coeff d t := by
    have he : (t^3*coeff d t - coeff d 1) * (15*d^2) =
        5*(d^2-t^2)*(t^3-1) + (t-1)^2*(2*t^3+4*t^2+6*t+3) := by
      unfold coeff
      rw [min_eq_left ht', max_eq_left ht, min_eq_left (by linarith : 1 ≤ d), max_self]
      field_simp
      ring
    have hp : 0 ≤ d^2-t^2 := by nlinarith
    have hq : 0 ≤ t^3 - 1 := by nlinarith [pow_le_pow_left₀ zero_le_one ht 3]
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (by positivity : 0 < 15*d^2), he]
    positivity
  have he : -(t^3*coeff d t) * (15*d^2) =
      (d-t)^2*(2*d^3 + 4*d^2*t + 6*d*t^2 + 3*t^3) := by
    unfold coeff mass
    rw [min_eq_left ht', max_eq_left ht]
    field_simp
    ring
  refine ⟨hsmall.trans hmono, ?_⟩
  rw [← neg_nonneg, ← mul_nonneg_iff_of_pos_right (by positivity : 0 < 15*d^2), he]
  positivity

lemma field_zero (hR : 0 < R) (hd : 1 < d) (hy : d*R ≤ ‖y-x‖) : field x R d y = 0 := by
  rw [field, coeff_zero hd ((le_div_iff₀ hR).mpr hy),zero_smul]

lemma field_bound (hR : 0 < R) (hl : 1.29 ≤ d) (hu : d ≤ 1.411) (y : V) :
    ‖field x R d y‖ ≤ R/5 := by
  by_cases hy : d*R ≤ ‖y-x‖
  · rw [field_zero hR (by linarith) hy,norm_zero]; positivity
  let t := ‖y-x‖/R
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ d := ((div_le_iff₀ hR).mpr (le_of_not_ge hy))
  have hh : |coeff d t| * t ≤ 1/5 := by
    rcases le_total t 1 with hm|hm
    · simpa using mul_le_mul (coeff_small hl hu ht hm) hm ht (by norm_num)
    obtain ⟨ha,hb⟩ := coeff_large hl hu hm ht'
    have hp : t ≤ t^3 := by nlinarith [pow_le_pow_right₀ hm (show 1 ≤ 3 by decide)]
    refine (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans ?_
    rw [mul_comm, ← abs_of_nonneg (pow_nonneg ht 3), ← abs_mul]
    exact abs_le.mpr ⟨ha,by linarith⟩
  rw [field,norm_smul,Real.norm_eq_abs,show ‖y-x‖ = t*R from (div_mul_cancel₀ _ hR.ne').symm]
  rw [mul_div_cancel_right₀ _ hR.ne', ←mul_assoc]
  simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hh hR.le

end Neumann.Endpoint.Transport
