-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedMajor

@[expose] public section

/-! # Integrated defect for a finite sum of radial confinements -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}
variable {ι : Type} [Fintype ι] (S : Shells ι) {h : ℝ}

-- Adapted from HeatBalanceIntegral in the companion point comparison.

/-- Coefficient independent of the time step. -/
def constant (n : ℕ) :=
  2 * heatCostFactor S.A * (heatInflate n * (∫ x : Space n, S.weight x) +
    (∫ x : Space n, S.weight x * ‖x‖^3))

theorem Shells.balance (hi : Integrable (S.weight (n := n)))
    (hj : Integrable (fun x : Space n => S.weight x * ‖x‖ ^ 3))
    (hh : 0 < h) (hh' : h ≤ 1) :
    Integrable (defect (n := n) S.weight (drift S.force h) h) (volume.prod volume) ∧
    (∫ p : Space n × Space n, defect S.weight (drift S.force h) h p ∂volume.prod volume) ≤
      constant S n * (h * Real.sqrt h) := by
  have hc := S.cont_weight (n := n)
  have hd : Continuous (drift (S.force (n := n)) h) :=
    continuous_id.sub (S.cont_force.const_smul h)
  have hx : Continuous (fun x : Space n => S.weight x * ‖x‖^3) :=
    hc.mul (continuous_norm.pow 3)
  obtain ⟨hi₁,he₁⟩ := heatTransfer_integral hd
    (show 0 < 2*h by positivity) hc (S.weight_nn) hi
  obtain ⟨hi₂,he₂⟩ := heatTransfer_integral hd hh hx
    (fun x => mul_nonneg (S.weight_nn x) (by positivity)) hj
  have hM : Integrable (heatMajor (n := n) S h) (volume.prod volume) :=
    (hi₁.const_mul (heatInflate n)).add hi₂
  let K := h * Real.sqrt h * heatCostFactor S.A
  let G : Space n × Space n → ℝ := defect S.weight (drift S.force h) h
  have hG : Continuous G := by
    have hp : Continuous (fun p : Space n × Space n =>
        pair S.weight (drift S.force h) h p.1 p.2) := by
      unfold pair heatDensity
      fun_prop
    exact (hp.sub (hp.comp continuous_swap)).abs.mul (continuous_fst.sub continuous_snd).norm
  have hJ : Integrable (fun p : Space n × Space n =>
      K * (heatMajor S h p + heatMajor S h p.swap)) (volume.prod volume) :=
    (hM.add hM.swap).const_mul K
  have hD : Integrable G (volume.prod volume) := by
    apply hJ.mono' hG.aestronglyMeasurable
    refine .of_forall fun p => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ G p by unfold G defect; positivity)]
    exact heatMajor_defect S hh hh' _ _
  refine ⟨hD,(integral_mono hD hJ (fun p => heatMajor_defect S hh hh' _ _)).trans ?_⟩
  rw [integral_const_mul,integral_add hM
    (show Integrable (fun p : Space n × Space n => heatMajor S h p.swap) (volume.prod volume)
      from hM.swap), integral_prod_swap]
  have hmass : (∫ p : Space n × Space n, heatMajor S h p ∂volume.prod volume) =
      heatInflate n * (∫ x : Space n, S.weight x) + (∫ x : Space n, S.weight x * ‖x‖^3) := by
    unfold heatMajor
    rw [integral_add (hi₁.const_mul (heatInflate n)) hi₂,integral_const_mul,he₁,he₂]
  rw [hmass,constant]
  unfold K
  exact le_of_eq (by ring)

end Weighted
