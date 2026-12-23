module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerBase

@[expose] public section

/-!
# Distribution and first moments of the charge law

For an intermediate charge `s`, the two partial moments give the expected distances from `s`
to independent charges below and above it.
-/

open MeasureTheory Set Filter
open scoped Topology Gradient ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

local notation "J" => Ioo (0:ℝ) 1
local notation "ρ" => chargeMeasure

/-- The charge lies strictly between zero and one almost surely. -/
theorem charges_ae : ∀ᵐ u : ℝ ∂ρ, u ∈ J :=
  Z.charge_ae_interior

/-- The identity function is integrable under the charge law. -/
theorem charges_id : Integrable (fun x : ℝ => x) ρ := by
  have : IsProbabilityMeasure ρ := Z.l13Law.2.1
  refine (integrable_const (1:ℝ)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [charges_ae] with x hx
  rw [Real.norm_of_nonneg hx.1.le]
  exact hx.2.le

/-- Rewrite the integral up to `s` using the charge density with respect to volume. -/
theorem charges_left (s : ℝ) (f : ℝ → ℝ) :
    (∫ u in Iic s, f u ∂ρ) = ∫ u in Ioc 0 s, f u * bulkLaw u := by
  have he : Iic s =ᵐ[ρ] Ioc 0 s := by
    filter_upwards [charges_ae] with x hx
    exact ⟨fun h => ⟨hx.1,h⟩,fun h => h.2⟩
  rw [setIntegral_congr_set he]
  change (∫ u in Ioc 0 s, f u ∂volume.withDensity
    (fun u => ((Real.toNNReal (bulkLaw u) : NNReal) : ℝ≥0∞))) = _
  rw [setIntegral_withDensity_eq_setIntegral_smul₀ S.bulkLaw_measurable.real_toNNReal.aemeasurable
    f measurableSet_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  rw [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ (S.bulkLaw_nonneg u),mul_comm]

/-- The mass up to `s` is the polynomial `F` evaluated at its cube root. -/
theorem charge_left (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ _ in Iic s, (1:ℝ) ∂ρ) = F (s^(1/3:ℝ)) := by
  rw [charges_left]
  simp only [one_mul]
  change (∫ x in Ioc 0 s, bulkLaw x) = _
  rw [← intervalIntegral.integral_of_le hs.1]
  refine (Z.l13Law.2.2.2.2.2.1 s hs).trans ?_
  unfold F
  rw [← Real.rpow_mul_natCast hs.1]
  norm_num

/-- The truncated first moment is the boundary term minus the integrated distribution. -/
theorem charge_moment_left (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∫ x in Iic s, x ∂ρ) = s*F (s^(1/3:ℝ))-M (s^(1/3:ℝ)) := by
  have he : (∫ u in Ioc 0 s, u * bulkLaw u) =
      ∫ u in Ioc 0 s, (u^(1/3:ℝ) - u)/2 := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rcases (hu.2.trans hs.2).eq_or_lt with rfl|hlt
    · norm_num [bulkLaw]
    · rw [bulkLaw,ite_eq_left ⟨hu.1,hlt⟩,cube_div hu.1]
      field_simp [hu.1.ne']
  have hp : Continuous (fun u : ℝ => u^(1/3:ℝ)) := by fun_prop (disch := norm_num)
  rw [charges_left,he,← intervalIntegral.integral_of_le hs.1.le,
      intervalIntegral.integral_div,intervalIntegral.integral_sub (hp.intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),integral_rpow (Or.inl (by norm_num)),integral_id]
  have h3 : (s^(1/3:ℝ))^3 = s := by rw [← Real.rpow_mul_natCast hs.1.le]; norm_num
  have h4 : s^(1/3+1:ℝ) = (s^(1/3:ℝ))^4 := by
    rw [← Real.rpow_mul_natCast hs.1.le]; norm_num
  rw [h4, Real.zero_rpow (by norm_num : (1/3+1:ℝ) ≠ 0), F, M, h3]
  generalize hc : s^(1/3:ℝ) = u at *
  rw [← h3]
  ring

/-- The mean charge is one eighth. -/
theorem charge_moment : (∫ x : ℝ, x ∂ρ) = 1/8 := by
  have h := charge_moment_left (show (1:ℝ) ∈ Ioc 0 1 by norm_num)
  rw [Measure.restrict_eq_self_of_ae_mem (s:=Iic (1:ℝ)) (charges_ae.mono (fun _ hx => hx.2.le))] at h
  norm_num [F,M] at h
  exact h

/-- Mass strictly above an interior charge. -/
theorem charge_right (hs : s ∈ J) :
    (∫ _ in Ioi s, (1:ℝ) ∂ρ) = 1 - F (s^(1/3:ℝ)) := by
  have : IsProbabilityMeasure ρ := Z.l13Law.2.1
  have he := integral_add_compl measurableSet_Iic (s:=Iic s) (μ:=ρ) (integrable_const (1:ℝ))
  rw [compl_Iic, charge_left (Ioo_subset_Icc_self hs), show (∫ _ : ℝ, (1:ℝ) ∂ρ) = 1 by simp] at he
  linarith only [he]

/-- Expected distance below the threshold, with zero contribution from larger charges. -/
theorem charge_before (hs : s ∈ J) :
    (∫ u in Iic s, s-u ∂ρ) = M (s^(1/3:ℝ)) := by
  have : IsProbabilityMeasure ρ := Z.l13Law.2.1
  rw [integral_sub (integrable_const s) charges_id.integrableOn,
    charge_moment_left (Ioo_subset_Ioc_self hs)]
  have he := charge_left (Ioo_subset_Icc_self hs)
  rw [setIntegral_const,smul_eq_mul,mul_one] at he
  rw [setIntegral_const,smul_eq_mul,he]
  ring

/-- Expected excess over the threshold, with zero contribution from smaller charges. -/
theorem charge_after (hs : s ∈ J) :
    (∫ v in Ioi s, v-s ∂ρ) = 1/8 - s + M (s^(1/3:ℝ)) := by
  have : IsProbabilityMeasure ρ := Z.l13Law.2.1
  have he := integral_add_compl measurableSet_Iic (s:=Iic s) charges_id
  rw [compl_Iic, charge_moment_left (Ioo_subset_Ioc_self hs),charge_moment] at he
  have hr := charge_right hs
  rw [setIntegral_const,smul_eq_mul,mul_one] at hr
  rw [integral_sub charges_id.integrableOn (integrable_const s),setIntegral_const,smul_eq_mul,hr]
  linarith only [he]

end LiVariance
