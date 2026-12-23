module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianLaw

@[expose] public section

/-!
# A horizontal integral with a variable upper endpoint

Only the height derivative of the integrand is needed. The moving-endpoint
term is controlled by continuity on a short horizontal interval.
-/

open Metric Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ

/-- Integral along the horizontal segment from the axis to p at fixed height. -/
def streamHorizontal (A : H → ℝ) (p : H) : ℝ := ∫ s in (0:ℝ)..p.1, A (s,p.2)

variable {A C : H → ℝ}

theorem streamHorizontal_continuous (hA : Continuous A) :
    Continuous (streamHorizontal A) := by
  have h := intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun z s : ℝ => A (s,z)) (μ := volume) (a₀ := 0)
    (show Continuous (fun p : H => A (p.2,p.1)) from
      hA.comp (continuous_snd.prodMk continuous_fst))
  exact h.comp (continuous_snd.prodMk continuous_fst)

private theorem streamEndpoint (hA : Continuous A) (p : H) :
    HasFDerivAt (fun y : H => ∫ s in p.1..y.1, A (s,y.2))
      (A p • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d,hd,hball⟩ := Metric.continuousAt_iff.mp
    (hA.continuousAt (x := p)) ε hε
  filter_upwards [Metric.ball_mem_nhds p hd] with y hy
  have hs : ‖∫ s in p.1..y.1, (A (s,y.2) - A p)‖ ≤ ε * |y.1 - p.1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [← dist_eq_norm]
    apply le_of_lt
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hy
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨?_,hy.2⟩
    have hh := hy.1
    rw [Real.dist_eq,abs_lt] at hh ⊢
    rcases le_total p.1 y.1 with h|h
    · rw [uIoc_of_le h] at hu
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    · rw [uIoc_of_ge h] at hu
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hc : Continuous (fun s => A (s,y.2)) :=
    hA.comp (continuous_id'.prodMk continuous_const)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (intervalIntegrable_const (c := A p)),intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (y.1-p.1)] at hs
  rw [intervalIntegral.integral_same, sub_zero]
  exact hs.trans (mul_le_mul_of_nonneg_left (norm_fst_le (y-p)) hε.le)

theorem streamHorizontal_deriv (hA : Continuous A) (hC : Continuous C)
    (hd : ∀ s z, HasDerivAt (fun y => A (s,y)) (C (s,z)) z) (p : H) :
    HasFDerivAt (streamHorizontal A)
      (A p • ContinuousLinearMap.fst ℝ ℝ ℝ +
       streamHorizontal C p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hc (z : ℝ) : Continuous (fun s => A (s,z)) :=
    hA.comp (continuous_id'.prodMk continuous_const)
  obtain ⟨K,hK⟩ := (isCompact_uIcc (a := 0) (b := p.1) |>.prod
    (isCompact_Icc (a := p.2-1) (b := p.2+1))).exists_bound_of_continuousOn hC.continuousOn
  have hg : HasDerivAt (fun z => ∫ s in (0:ℝ)..p.1, A (s,z))
      (streamHorizontal C p) p.2 := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z s => A (s,z)) (F' := fun z s => C (s,z))
      (μ := volume) (a := 0) (b := p.1) (bound := fun _ => K)
      (Icc_mem_nhds (show p.2-1 < p.2 by linarith) (show p.2 < p.2+1 by linarith))
      (.of_forall fun z => (hc z).aestronglyMeasurable)
      ((hc p.2).intervalIntegrable _ _) ?_ ?_ intervalIntegrable_const ?_).2
    · exact (hC.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable
    · exact .of_forall fun s hs z hz => hK (s,z) ⟨uIoc_subset_uIcc hs,hz⟩
    · exact .of_forall fun s _ z _ => hd s z
  convert! (streamEndpoint hA p).add (hg.comp_hasFDerivAt p hasFDerivAt_snd) using 1
  ext y
  exact ((add_comm _ _).trans (intervalIntegral.integral_add_adjacent_intervals
    ((hc y.2).intervalIntegrable 0 p.1) ((hc y.2).intervalIntegrable p.1 y.1))).symm

end Neumann
