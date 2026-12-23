module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3. Proofs assisted by OpenAI Codex.
public import LiJensenCurve
public import LiJensenSpatial
public import LiLayerReserve

@[expose] public section

/-!
Integrate the split Jensen difference with the charge weight. The reserve controls both costs
together.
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

open LiVariance (D D_nonneg deficit_int)

/-- Charge decomposition for every positive a. Cancellation in ENNReal
is used only after the finite full-space integrals are evaluated. -/
theorem jensen_identity (ht : TrialDensity h cap decay) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal
        ((Kv h a t x + Ktail h a t x)/t^5) ∂ν ∂volume) =
      ENNReal.ofReal (9/4 * D h (a^3)) := by
  have hh := ht.positive
  have hp := pow_pos ha 3
  have hd := D_nonneg hh hp
  have hm : Measurable (fun t : ℝ => ∫⁻ x, ENNReal.ofReal
      ((Kv h a t x + Ktail h a t x)/t^5) ∂ν) := by
    apply Measurable.lintegral_prod_right
    exact (((Kv_measurable hh measurable_const measurable_fst measurable_snd).add
      (Ktail_measurable hh measurable_const measurable_fst measurable_snd)).div
        (measurable_fst.pow_const 5)).ennreal_ofReal
  have hB : 0 ≤ raw.B h (a^3) := (((Y.l9_of X.l3 X.l4 X.l4Substitution X.l5 X.l6 hh).2.2
    (a^3) hp).2.2.2.1.1).le
  have hc : 0 ≤ (a^3)^(-(2/3):ℝ) * (9/4*raw.B h (a^3)) := by positivity
  apply (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := (a^3)^(-(2/3):ℝ) *
    (9/4*raw.B h (a^3))))).mp
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hd) hc,
    show 9/4 * D h (a^3) + (a^3)^(-(2/3):ℝ) * (9/4*raw.B h (a^3)) =
      9/4 * raw.power h by unfold D; ring,← mean_lintegral hh ha,
    ← flat_budget ht,← lintegral_add_left hm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htp
  exact jensen_slice hh (a := a) htp

/-- Multiply the fixed-scale identity by half the nonnegative weight at charge parameter a. -/
theorem jensen_weighted (ht : TrialDensity h cap decay) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal
        ((Kv h a t x + Ktail h a t x)/t^5*(1-a^4)/2) ∂ν ∂volume) =
      ENNReal.ofReal (9/8*((1-a^4)*D h (a^3))) := by
  have hp := sub_nonneg.mpr (pow_le_one₀ ha.le hu (n:=4))
  have he (x : ℝ) : ENNReal.ofReal (x*(1-a^4)/2) =
      ENNReal.ofReal ((1-a^4)/2)*ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ (1-a^4)/2 by positivity)]
    congr 1
    ring
  simp_rw [he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [jensen_identity ht ha,← ENNReal.ofReal_mul (show 0 ≤ (1-a^4)/2 by positivity)]
  congr 1
  ring

/-- Li §3. The sum of the two unnormalised costs fits into the
screening reserve without any hypothesis beyond a trial density. -/
theorem jensen_bound (ht : TrialDensity h cap decay) :
    (∫⁻ a in Ioo (0:ℝ) (4/7), ∫⁻ t in Ioi (0:ℝ), ∫⁻ x,
      ENNReal.ofReal ((Kv h a t x + Ktail h a t x)/t^5*(1-a^4)/2) ∂ν ∂volume ∂volume)
      ≤ ENNReal.ofReal (reserve h) := by
  have hu : (4/7:ℝ) ≤ 1 := by norm_num
  have hi := (deficit_int ht.positive ht.mass_ge_one).mono_set (Ioo_subset_Ioo le_rfl hu)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (retained ht))
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) (4/7))]
      (fun a => 9/8*((1-a^4)*D h (a^3))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    have ha0 : 0 < a := ha.1
    have hap := sub_nonneg.mpr (pow_le_one₀ ha0.le (ha.2.le.trans hu) (n:=4))
    exact mul_nonneg (by norm_num) (mul_nonneg hap (D_nonneg ht.positive (pow_pos ha0 _)))
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) hn]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  exact jensen_weighted ht ha.1 (ha.2.le.trans hu)

end YongLi
