module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiSpectralCost
public import LiJensenMeas

@[expose] public section

/-!
# From spectral bounds to the directed oscillation estimate

Integrating the fixed-scale identity identifies the spread with the weighted variance cost.
Finiteness then gives the real-valued oscillation estimate.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

variable {h : R3 → ℝ} {cap decay t : ℝ}
local notation "α₀" => (Ioo (0:ℝ) (4/7))

/-- Identify the scaled band energy with the retained integral of the variance kernel. -/
theorem band_lintegral (hh : PositiveDensity h cap decay) (ht : 0 < t) :
    ENNReal.ofReal (band (flat h t) t / t^5) =
    ∫⁻ a in α₀, ∫⁻ x, ENNReal.ofReal (Kv h a t x / t^5 * (1-a^4) / 2) ∂ν := by
  obtain ⟨h1,h2⟩ := flat_lp hh ht
  have hi := (band_spectral h1 h2 t).1
  rw [band,← integral_const_mul, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal ((hi.const_mul _).div_const _) ?_]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    have ha0 : 0 ≤ 1-a^4 := sub_nonneg.mpr (pow_le_one₀ ha.1.le (ha.2.le.trans (by norm_num)))
    have hmul (x : R3) : Kv h a t x / t^5 * (1-a^4) / 2 =
        ((1-a^4)/2/t^5) * Kv h a t x := by ring
    simp_rw [hmul,ENNReal.ofReal_mul (by positivity : 0 ≤ (1-a^4)/2/t^5)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Kv_lintegral hh ht,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    have ha0 : 0 ≤ 1-a^4 := sub_nonneg.mpr (pow_le_one₀ ha.1.le (ha.2.le.trans (by norm_num)))
    have hb : 0 ≤ ballJump (flat h t) (a*t) := integral_nonneg fun _ => jump_nn _ _
    dsimp
    positivity

/-- Exchange the two scale integrations to identify the spread with the weighted cost. -/
theorem spread_eq (hh : PositiveDensity h cap decay) :
    spread h = weightedCost Kv h := by
  unfold weightedCost spread
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
      (fun _ ht => band_lintegral hh ht))
  apply Measurable.aemeasurable
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  have hm := Kv_measurable hh (a:=fun p : (ℝ × ℝ) × R3 => p.1.1)
    (t:=fun p => p.1.2) (x:=fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop)
  fun_prop

/-- A finite weighted variance cost controls the directed oscillations of a regular density. -/
theorem oscillation_cost (hh : PositiveDensity h cap decay)
    (hk : weightedCost Kv h ≠ ⊤) : Oscillation h (weightedCost Kv h).toReal := by
  refine oscillation_of_full hh ENNReal.toReal_nonneg (fun B hB => ?_)
  refine (full_le_spread hh hB).trans_eq ?_
  rw [spread_eq hh,ENNReal.ofReal_mul (by unfold eta; positivity : 0 ≤ 35/(2*eta)*B^2),ENNReal.ofReal_toReal hk]

end YongLi
