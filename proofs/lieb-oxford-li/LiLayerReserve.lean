module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerBound
public import LiCovariance
public import LiReduction

@[expose] public section

/-!
# The retained part of the screening deficit

Change variables to the cube root of charge. The contribution above four sevenths covers the
variance cost, leaving the lower interval for the density estimates.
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

open LiebOxford.Blueprint.OneSided (bulkLaw)
open LiVariance (D tau)
open Neumann.Endpoint (chargeDefect charge_defect_identity)

/-- Change variables from charge to its cube root in the open unit interval. -/
theorem cubic_charge (g : ℝ → ℝ) :
    (∫ x in Ioo (0:ℝ) 1, g x) = ∫ a in Ioo (0:ℝ) 1, 3*a^2*g (a^3) := by
  have he : (fun x : ℝ => x^3) '' Ioo (0:ℝ) 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨pow_pos ht.1 _,pow_lt_one₀ ht.1.le ht.2 (by decide)⟩
    · intro hx
      exact ⟨x^(1/3:ℝ),⟨Real.rpow_pos_of_pos hx.1 _,
        Real.rpow_lt_one hx.1.le hx.2 (by norm_num)⟩,LiVariance.root_cube hx.1.le⟩
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun x : ℝ => x^3)
      (3*x^2) (Ioo 0 1) x := fun x _ => by simpa using (hasDerivAt_pow 3 x).hasDerivWithinAt
  have hm : MonotoneOn (fun x : ℝ => x^3) (Ioo (0:ℝ) 1) :=
    fun _ hx _ _ hxy => pow_le_pow_left₀ hx.1.le hxy _
  have hc := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hd hm g
  simpa only [he,smul_eq_mul] using hc

/-- Express the Euler deficit as the weighted integral of the charge deficit. -/
theorem deficit_identity (hh : PositiveDensity h cap decay) :
    oEulerDeficit h = 9/8 * (∫ a in Ioo (0:ℝ) 1, (1-a^4)*D h (a^3)) := by
  have h16 : L16Statement := C0.Z.l16_of (Y.l9_of X.l3 X.l4 X.l4Substitution X.l5 X.l6)
    (Y.l11c_of X.l3 X.l3b X.l4 X.l4Substitution X.l5 X.l6)
  obtain ⟨_,he⟩ := charge_defect_identity hh h16
  refine he.symm.trans ?_
  rw [cubic_charge,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hp := hx.1
  have hu : 0 < x^3 ∧ x^3 < 1 := ⟨pow_pos hp _,pow_lt_one₀ hp.le hx.2 (by decide)⟩
  have hpos : (x^3)^(2/3:ℝ) = x^2 := by
    rw [← Real.rpow_natCast_mul hp.le, show (3:ℕ)*(2/3:ℝ) = 2 by norm_num]
    norm_num
  have hneg : (x^3)^(-(2/3):ℝ) = (x^2)⁻¹ := by rw [Real.rpow_neg hu.1.le,hpos]
  simp only [bulkLaw, ite_eq_left hu, chargeDefect,D,hneg,hpos]
  field_simp
  ring

/-- The reserve covers the entire weighted deficit below the cutoff. -/
theorem retained (ht : TrialDensity h cap decay) :
    9/8 * (∫ a in Ioo (0:ℝ) (4/7), (1-a^4)*D h (a^3)) ≤ reserve h := by
  have hh := ht.positive
  have hm := ht.mass_ge_one
  obtain ⟨hr,hb⟩ := LiVariance.rate_bound hh hm
  have hcov := (LiVariance.covariance hh hm hr).trans hb
  have hi := LiVariance.deficit_int hh hm
  have h1 : (0:ℝ) ≤ tau := by norm_num [tau]
  have h2 : tau ≤ (1:ℝ) := by norm_num [tau]
  have hs := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h1).mpr
      (hi.mono_set (Ioo_subset_Ioo le_rfl h2)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h2).mpr
      (hi.mono_set (Ioo_subset_Ioo h1 le_rfl)))
  simp only [intervalIntegral.integral_of_le h1,intervalIntegral.integral_of_le h2,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hs
  rw [reserve,deficit_identity hh, ← hs]
  unfold tau at *
  linarith only [hcov]

end YongLi
