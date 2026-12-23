module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3. Proofs assisted by OpenAI Codex.
-- Portions adapted from G. K. Pálsson, LO_C0_Y_L7.lean v1.1,
-- Apache-2.0 (see LICENSE, NOTICE and PALSSON-NOTICE in the repository root).
public import LiJensenIdentity
public import LiJensenMeas

@[expose] public section

/-!
Integrate the pointwise Jensen identity over the ball centers using translation invariance.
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

/-- At each positive radius parameter the spatial charge integral splits into the two costs
and the charge of the mean. -/
theorem jensen_slice (hh : PositiveDensity h cap decay) {a t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal ((Kv h a t x + Ktail h a t x)/t^5) ∂ν) +
      (∫⁻ x, ENNReal.ofReal (phiCharge 1 (meanScaled h a t x)/t^5) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (phiCharge 1 (t^3*h x)/t^5) ∂ν := by
  have hc := hh.smooth.continuous
  have hmeas : Measurable (fun x => ENNReal.ofReal ((Kv h a t x + Ktail h a t x)/t^5)) :=
    (((Kv_measurable hh measurable_const measurable_const measurable_id).add
      (Ktail_measurable hh measurable_const measurable_const
        measurable_id)).div_const _).ennreal_ofReal
  have hF : Measurable (fun p : R3 × R3 => ENNReal.ofReal
      (phiCharge 1 (t^3*h (p.1+(a*t) • p.2))/t^5)) := by
    apply Measurable.ennreal_ofReal
    unfold phiCharge
    fun_prop
  rw [← lintegral_add_left hmeas]
  refine Eq.trans (b:=∫⁻ x, ∫⁻ z, ENNReal.ofReal
    (phiCharge 1 (t^3*h (x+(a*t) • z))/t^5) ∂disk ∂ν) ?_ ?_
  · apply lintegral_congr
    intro x
    have hm : 0 ≤ meanScaled h a t x :=
      integral_nonneg fun _ => mul_nonneg (pow_nonneg ht.le _) (hh.pos _).le
    have hi : Integrable (fun z => phiCharge 1 (t^3*h (x+(a*t) • z))/t^5) disk :=
      disk_integrable (by unfold phiCharge; fun_prop)
    have hn : 0 ≤ᵐ[disk] (fun z => phiCharge 1 (t^3*h (x+(a*t) • z))/t^5) :=
      ae_of_all _ fun _ => div_nonneg (phiCharge_nonneg zero_le_one
        (mul_nonneg (pow_nonneg ht.le _) (hh.pos _).le)) (pow_nonneg ht.le _)
    rw [← ENNReal.ofReal_add
      (div_nonneg (add_nonneg (Kv_nonneg _ _ _ _) (Ktail_nonneg hh a t x)) (pow_nonneg ht.le _))
      (div_nonneg (phiCharge_nonneg zero_le_one hm) (pow_nonneg ht.le _)),
      ← add_div,jensen_point hh,← ofReal_integral_eq_lintegral_ofReal hi hn,integral_div]
  · rw [lintegral_lintegral_swap hF.aemeasurable]
    have htrans (z : R3) :
        (∫⁻ x, ENNReal.ofReal (phiCharge 1 (t^3*h (x+(a*t) • z))/t^5) ∂ν) =
        ∫⁻ x, ENNReal.ofReal (phiCharge 1 (t^3*h x)/t^5) ∂ν := by
      have : (ν).IsAddRightInvariant := by rw [Y.raw_space_eq]; infer_instance
      exact lintegral_add_right_eq_self (fun x =>
        ENNReal.ofReal (phiCharge 1 (t^3*h x)/t^5)) ((a*t) • z)
    simp_rw [htrans]
    simp

end YongLi
