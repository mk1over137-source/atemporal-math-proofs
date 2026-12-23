module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportProfile

@[expose] public section

/-!
# Divergence of the radial transport field

Away from its two transition spheres the divergence equals the quadratic profile
minus a constant weight on the inner ball.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {d t R : ℝ} {x y : V}

lemma coeff_deriv (hd : 1 < d) (ht : 0 < t) (h₁ : t ≠ 1) (h₂ : t ≠ d) :
    ∃ b : ℝ, HasDerivAt (coeff d) b t ∧
      3*coeff d t + b*t = max (1-t^2/d^2) 0 - (if t < 1 then mass d else 0) := by
  have hd' : 0 < d := by linarith
  rcases lt_or_gt_of_ne h₂ with hs|hs
  · have hp : 0 ≤ 1 - t^2/d^2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ ht.le hs.le 2))
    rw [max_eq_left hp]
    have hdv := ((hasDerivAt_pow 2 t).mul_const (5*d^2)⁻¹).const_sub (1/3:ℝ)
    rcases lt_or_gt_of_ne h₁ with ha|ha
    · have he : coeff d =ᶠ[𝓝 t] (fun v => 1/3 - v^2*(5*d^2)⁻¹ - (mass d/3)) := by
        filter_upwards [gt_mem_nhds ha,gt_mem_nhds hs] with v hv hv'
        simp [coeff,min_eq_left (le_of_lt hv'),max_eq_right (le_of_lt hv)]
      refine ⟨_,(hdv.sub_const (mass d/3)).congr_of_eventuallyEq he,?_⟩
      rw [he.eq_of_nhds,ite_eq_left ha]; norm_num; ring
    · have he : coeff d =ᶠ[𝓝 t] (fun v => 1/3 - v^2*(5*d^2)⁻¹ - (mass d/3)*(v^3)⁻¹) := by
        filter_upwards [lt_mem_nhds ha,gt_mem_nhds hs] with v hv hv'
        simp [coeff,min_eq_left (le_of_lt hv'),max_eq_left (le_of_lt hv)]
      have hg := ((hasDerivAt_pow 3 t).inv (by positivity)).const_mul (mass d/3)
      refine ⟨_,(hdv.fun_sub hg).congr_of_eventuallyEq he,?_⟩
      rw [he.eq_of_nhds,ite_eq_right (not_lt.mpr ha.le)]
      norm_num
      field_simp
      ring
  · have he : coeff d =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [lt_mem_nhds hs] with v hv using coeff_zero hd (le_of_lt hv)
    have hp : 1 - t^2/d^2 ≤ 0 := sub_nonpos.mpr ((one_le_div (by positivity)).mpr
      (pow_le_pow_left₀ hd'.le hs.le 2))
    refine ⟨_,(hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he,?_⟩
    rw [he.eq_of_nhds,ite_eq_right (by linarith : ¬ t < 1),max_eq_right hp]
    ring

lemma field_div (hR : 0 < R) (hd : 1 < d) :
    ∀ᵐ y, DifferentiableAt ℝ (field x R d) y ∧
      fluxDiv (field x R d) y = max (1 - ‖y-x‖^2/(d*R)^2) 0 -
        (if ‖y-x‖ < R then mass d else 0) := by
  filter_upwards [off_sphere x R,off_sphere x (d*R),off_sphere x 0] with y hy hy' hxy
  have ht : 0 < ‖y-x‖ := (norm_nonneg _).lt_of_ne hxy.symm
  obtain ⟨b,hb,he⟩ := coeff_deriv hd (div_pos ht hR)
    (by rw [Ne,div_eq_iff hR.ne',one_mul]; exact hy)
    (by rw [Ne,div_eq_iff hR.ne']; exact hy')
  let Y := fun z : V => z-x
  have hl : HasFDerivAt Y (ContinuousLinearMap.id ℝ V) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have hf := (hl.norm_sq.sqrt (by change ‖y-x‖^2 ≠ 0; positivity)).mul_const R⁻¹
  simp only [Real.sqrt_sq (norm_nonneg _),← div_eq_mul_inv] at hf
  have hc := hb.comp_hasFDerivAt y hf
  refine ⟨(hc.smul hl).differentiableAt,?_⟩
  have hz : fluxDiv Y y = 3 := by
    rw [fluxDiv,hl.fderiv]
    simp
  change fluxDiv (fun z => (coeff d ∘ fun w => ‖Y w‖/R) z • Y z) y = _
  rw [fluxDiv_smul hc.differentiableAt hl.differentiableAt,hz,hc.fderiv]
  simp only [div_lt_one hR, show (‖y-x‖/R)^2/d^2 = ‖y-x‖^2/(d*R)^2 by ring] at he
  rw [←he]
  simp [Y]
  field_simp
  have hz' : ⟪y,y-x⟫_ℝ - ⟪x,y-x⟫_ℝ = ‖y-x‖^2 := by rw [← inner_sub_left,real_inner_self_eq_norm_sq]
  linear_combination b*hz'

end Neumann.Endpoint.Transport
