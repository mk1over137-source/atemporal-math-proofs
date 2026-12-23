module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3. Proofs assisted by OpenAI Codex.
-- Portions adapted from G. K. Pálsson, LO_C0_Y_L7.lean v1.1,
-- Apache-2.0 (see LICENSE, NOTICE and PALSSON-NOTICE in the repository root).
public import LiJensenIdentity
public import LiJensenScale

@[expose] public section

/-!
Relate the radial screening kernel to the charge of the mean density on the rescaled ball.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Integrating the screening kernel over space and positive radii gives the normalized
screening curve. -/
theorem curve_lintegral (hh : PositiveDensity h cap decay) {u : ℝ} (hu : 0 < u) :
    (∫⁻ r in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal (raw.bKernel h u (x,r)) ∂ν ∂volume) =
      ENNReal.ofReal (9/4*raw.B h u) := by
  have h7 : L7Statement := Y.l7_of X.l3 X.l4 X.l5 X.l6
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hi,_,_⟩ := h7 hh
  have hk := (hi u hu.le).2.2.1
  have hn : 0 ≤ᵐ[raw.cylinder] raw.bKernel h u := by
    filter_upwards [Y.ae_cylinder_pos] with p hp
    have hM : 0 ≤ raw.M h p.1 p.2 := (((X.l3 hh).2.2.2.2.2.2.1 p.2 hp.le).2.2 p.1).1
    exact div_nonneg (phiCharge_nonneg hu.le hM) (pow_nonneg hp.le 5)
  have he := ofReal_integral_eq_lintegral_ofReal hk hn
  rw [Units.cylinder,
    lintegral_prod_symm _ hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at he
  rw [Units.B,ite_eq_left hu,Y.raw_fieldFactor_eq,mul_one,
    ← mul_assoc,show (9:ℝ)/4*(4/9) = 1 by norm_num,one_mul]
  exact he.symm

/-- The radius substitution and charge normalization convert the kernel to the unit-charge
function of the scaled mean. -/
theorem curve_point (h : R3 → ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : R3) :
    (a^3)^(-(2/3):ℝ) * (a * raw.bKernel h (a^3) (x,a*t)) =
      phiCharge 1 (meanScaled h a t x) / t^5 := by
  have he : raw.M h x (a*t) = a^3 * meanScaled h a t x := by
    rw [Z.raw_ballMass_eq,disk_scale h x (mul_pos ha ht),meanScaled,integral_const_mul,mul_pow]
    ring
  have ht' : (a^3)^(-(2/3):ℝ) = (a^2)⁻¹ := by
    rw [Real.rpow_neg (by positivity),← Real.rpow_natCast_mul ha.le,
      show (3:ℕ)*(2/3:ℝ) = 2 by norm_num]
    norm_num
  have hs (m : ℝ) : max (a^3*m-a^3) 0 = a^3 * max (m-1) 0 := by
    rw [mul_max_of_nonneg _ _ (pow_nonneg ha.le 3),mul_zero,mul_sub,mul_one]
  simp only [Units.bKernel,he,ht',hs,phiCharge]
  field_simp

/-- Evaluate the integral of the unit-charge function of the mean at positive charge scale. -/
theorem mean_lintegral (hh : PositiveDensity h cap decay) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal
      (phiCharge 1 (meanScaled h a t x)/t^5) ∂ν ∂volume) =
      ENNReal.ofReal ((a^3)^(-(2/3):ℝ) * (9/4*raw.B h (a^3))) := by
  rw [ENNReal.ofReal_mul (by positivity),← curve_lintegral hh (pow_pos ha 3),
    positive_stretch ha (fun t => ∫⁻ x, ENNReal.ofReal (raw.bKernel h (a^3) (x,t)) ∂ν),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← curve_point h ha ht x, ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ha.le]

end YongLi
