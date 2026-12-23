module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3. Proofs assisted by OpenAI Codex.
-- Portions adapted from G. K. Pálsson, LO_C0_Y_L7.lean v1.1,
-- Apache-2.0 (see LICENSE, NOTICE and PALSSON-NOTICE in the repository root).
-- The radial lemma is public here. The two ranges share their pointwise reductions
-- between the integrability and integral calculations.
public import LiJensenBase

@[expose] public section

/-!
Integrate the charge function in the radius, splitting at the charge threshold. The spatial
integral then involves the four-thirds power of the density.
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

/-- Quadratic charge function with the squared positive excess over the threshold removed. -/
def phiCharge (u v : ℝ) : ℝ := v ^ 2 - max (v - u) 0 ^ 2

/-- With nonnegative charge and threshold the removed square is no larger than the original. -/
lemma phiCharge_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ phiCharge u v := by
  unfold phiCharge
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hu) hv) 2)

/-- Before the threshold the excess vanishes, leaving a linear integrand. -/
private lemma integral_phiCharge_below {a u r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hru : r ^ 3 * a = u) :
    IntegrableOn (fun t : ℝ => phiCharge u (t ^ 3 * a) / t ^ 5) (Ioc 0 r) volume ∧
    (∫ t in Ioc (0 : ℝ) r, phiCharge u (t ^ 3 * a) / t ^ 5) = 1 / 2 * a ^ 2 * r ^ 2 := by
  have heq : EqOn (fun t : ℝ => phiCharge u (t ^ 3 * a) / t ^ 5)
      (fun t => a ^ 2 * t) (Ioc 0 r) := by
    intro t ht
    have hle : t ^ 3 * a ≤ u :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 3) ha.le).trans_eq hru
    dsimp [phiCharge]
    rw [max_eq_right (sub_nonpos.mpr hle)]
    field_simp [ht.1.ne']
    ring
  constructor
  · exact ((continuous_id.const_mul (a ^ 2)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun heq.symm measurableSet_Ioc
  · rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_const_mul, integral_id]
    ring

/-- Beyond the threshold the two quadratic terms cancel to leave two integrable powers. -/
private lemma integral_phiCharge_above {a u r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hru : r ^ 3 * a = u) :
    IntegrableOn (fun t : ℝ => phiCharge u (t ^ 3 * a) / t ^ 5) (Ioi r) volume ∧
    (∫ t in Ioi r, phiCharge u (t ^ 3 * a) / t ^ 5) =
      2 * u * a * r⁻¹ - u ^ 2 / (4 * r ^ 4) := by
  have heq : EqOn (fun t : ℝ => phiCharge u (t ^ 3 * a) / t ^ 5)
      (fun t => 2 * u * a * t ^ (-2 : ℝ) - u ^ 2 * t ^ (-5 : ℝ)) (Ioi r) := by
    intro t ht
    have htpos : 0 < t := hr.trans ht
    have hge : u ≤ t ^ 3 * a :=
      hru.symm.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le ht.le 3) ha.le)
    dsimp [phiCharge]
    rw [max_eq_left (sub_nonneg.mpr hge),
      show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast],
      show t ^ (-5 : ℝ) = (t ^ 5)⁻¹ by
        rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast]]
    field_simp [htpos.ne']
    ring
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).const_mul (2 * u * a)
  have hi5 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hr).const_mul (u ^ 2)
  constructor
  · have hsub : IntegrableOn (fun t => 2 * u * a * t ^ (-2 : ℝ) - u ^ 2 * t ^ (-5 : ℝ))
        (Ioi r) volume := hi2.sub hi5
    exact hsub.congr_fun heq.symm measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hi2 hi5,
      integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr,
      integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hr]
    have hp1 : r ^ ((-2 : ℝ) + 1) = r⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    have hp4 : r ^ ((-5 : ℝ) + 1) = (r ^ 4)⁻¹ := by
      rw [show (-5 : ℝ) + 1 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
    rw [hp1, hp4]
    field_simp [hr.ne']
    ring

/-- Express the common factor of the two radial contributions in terms of density and charge. -/
private lemma phiCharge_radial_scale {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    a ^ 2 * ((u / a) ^ (1 / 3 : ℝ)) ^ 2 = a ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (div_pos hu ha).le,
    Real.div_rpow hu.le ha.le, Nat.cast_ofNat, show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num]
  have hdiv : a ^ 2 / a ^ (2 / 3 : ℝ) = a ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_sub ha]
    norm_num
  rw [← hdiv]
  ring

/-- Integrability and exact radial integral for positive density and charge threshold. -/
lemma integral_phiCharge_radial {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => phiCharge u (t ^ 3 * a) / t ^ 5) (Ioi (0 : ℝ)) volume ∧
    (∫ t in Ioi (0 : ℝ), phiCharge u (t ^ 3 * a) / t ^ 5) =
      (9 / 4 : ℝ) * a ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
  set r : ℝ := (u / a) ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hu ha) _
  have hru : r ^ 3 * a = u := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hu ha).le]
    norm_num
    field_simp [ha.ne']
  obtain ⟨hi₁, hv₁⟩ := integral_phiCharge_below ha hr hru
  obtain ⟨hi₂, hv₂⟩ := integral_phiCharge_above ha hr hru
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) :=
    Set.disjoint_left.mpr fun _ ht htr => (not_lt_of_ge ht.2) htr
  rw [← Ioc_union_Ioi_eq_Ioi hr.le]
  refine ⟨hi₁.union hi₂, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hi₁ hi₂, hv₁, hv₂]
  -- In units of a² r² the two pieces contribute 1/2 and 2 − 1/4.
  calc
    _ = 9 / 4 * (a ^ 2 * r ^ 2) := by
      rw [← hru]
      field_simp [hr.ne']
      ring
    _ = _ := by rw [phiCharge_radial_scale ha hu, mul_assoc]

/-- Whole-space constant-density comparison term. -/
theorem flat_budget (ht : TrialDensity h cap decay) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ y : R3, ENNReal.ofReal (phiCharge 1 (t^3*h y)/t^5) ∂ν ∂volume)
      = ENNReal.ofReal (9/4 * raw.power h) := by
  have hh := ht.positive
  have hc := hh.smooth.continuous
  have hmeas : Measurable (fun p : ℝ × R3 => ENNReal.ofReal
      (phiCharge 1 (p.1^3 * h p.2) / p.1^5)) := by
    apply Measurable.ennreal_ofReal
    unfold phiCharge
    fun_prop
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner (y : R3) :
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (phiCharge 1 (t^3 * h y) / t^5)) =
        ENNReal.ofReal (9/4 * h y ^ (4/3:ℝ)) := by
    obtain ⟨hi,hval⟩ := integral_phiCharge_radial (hh.pos y) zero_lt_one
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        div_nonneg (phiCharge_nonneg zero_le_one (mul_nonneg (pow_nonneg (le_of_lt ht) 3)
          (hh.pos y).le)) (pow_nonneg (le_of_lt ht) 5)), hval,Real.one_rpow,mul_one]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal (ht.power_integrable.const_mul (9/4 : ℝ))
    (ae_of_all _ fun y => by have := hh.pos y; positivity),integral_const_mul]
  rfl

end YongLi
