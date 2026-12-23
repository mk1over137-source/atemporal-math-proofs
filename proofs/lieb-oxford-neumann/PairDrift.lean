module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Calibration
public import UniformField

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b h : ℝ} {v w : V}


/-- A fixed distance from the diameter costs an order-h⁴ term for
the unnormalized energy, irrespective of the two cone errors. -/
theorem pair_drift (hb : 0 < b) (hh : 0 < h) (hB : b+h < B)
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : 2*h ≤ dist v w)
    {f : V → ℝ} (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (he : f v - f w = gap (offset B b) h) :
    cost (offset B b) h + 3*((2*b-dist v w)/(2*b^2))*h^4 ≤ dirichlet B f := by
  have hD : 0 < dist v w := by linarith
  have hmax : dist v w ≤ 2*b := by linarith [dist_le_norm_add_norm v w]
  have hgeom : (2*b-dist v w)/(2*b^2) ≤ offset B b - pairOffset B v w := by
    have hd' : (2*b-dist v w)/(2*b^2) ≤ 2/dist v w-1/b := by
      calc
        _ ≤ (2*b-dist v w)/(b*dist v w) := div_le_div_of_nonneg_left
          (by linarith) (by positivity) (by nlinarith)
        _ = _ := by field_simp
    unfold offset pairOffset regularPair
    linarith only [hd', pair_correction_le (by linarith : 0 < B) (by linarith : b < B) hv hw]
  obtain ⟨_,hs,hr⟩ := energy_calibration_nonneg hh hB hv hw hd hf
  rw [energy_calibration hh (by linarith) (by linarith) hd hf he]
  linarith only [hs,hr,mul_le_mul_of_nonneg_right hgeom (by positivity : 0 ≤ h^4)]

/-- The degree is chosen first. After it is fixed the Taylor error and
the deviation from the diameter may be made arbitrarily small. -/
theorem flux_parameters (a M : ℝ) {L ε : ℝ} (_hL : 0 < L) (hε : 0 < ε) :
    ∃ (n : ℕ) (η : ℝ), 0 < η ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      3*((n:ℝ)+5)*M*h^2 ≤ 2 ∧ 0 ≤ 3*(1-2*h^3/L^3-3/((n:ℝ)+2)) ∧
      6*a^2-ε ≤ 3*(1-2*h^3/L^3-3/((n:ℝ)+2))*(2*a^2-η)-12*((n:ℝ)+5)*M*η := by
  have ht : Tendsto (fun n : ℕ => 3/((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hc : Continuous (fun u : ℝ => 3*(1-u)*(2*a^2)) := by fun_prop
  obtain ⟨n,hn,hg⟩ := ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
    ((hc.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds
      (show 6*a^2-ε < 3*(1-(0:ℝ))*(2*a^2) by linarith)))).exists
  change 6*a^2-ε < 3*(1-3/((n:ℝ)+2))*(2*a^2) at hg
  change 3/((n:ℝ)+2) < 1 at hn
  let F := fun η h : ℝ => 3*(1-2*h^3/L^3-3/((n:ℝ)+2))*(2*a^2-η)-12*((n:ℝ)+5)*M*η
  have hp : 6*a^2-ε < F 0 0 := by simpa [F] using hg
  have hfc : Continuous (fun t => F t 0) := by unfold F; fun_prop
  have hposs : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  have hstep : ∀ᶠ η in 𝓝[>] (0:ℝ), 6*a^2-ε < F η 0 :=
    hfc.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hp)
  obtain ⟨η,hη,hg'⟩ := (hposs.and hstep).exists
  refine ⟨n,η,hη,?_⟩
  have hA : Continuous (fun h : ℝ => 3*((n:ℝ)+5)*M*h^2) := by fun_prop
  have hP : Continuous (fun h : ℝ => 3*(1-2*h^3/L^3-3/((n:ℝ)+2))) := by fun_prop
  have hF : Continuous (F η) := by unfold F; fun_prop
  have hj : 0 < 3*(1-2*(0:ℝ)^3/L^3-3/((n:ℝ)+2)) := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero]
    linarith
  filter_upwards [hA.continuousAt.continuousWithinAt.eventually (gt_mem_nhds
    (by simp : 3*((n:ℝ)+5)*M*(0:ℝ)^2 < 2)), hP.continuousAt.continuousWithinAt.eventually
    (lt_mem_nhds hj), hF.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hg')] with h ha hb hc'
  exact ⟨le_of_lt ha,le_of_lt hb,le_of_lt hc'⟩

end Neumann
