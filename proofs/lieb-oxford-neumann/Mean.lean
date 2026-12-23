module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import MeanCore

@[expose] public section

/-!
# Mean property for a three-dimensional smeared charge

This is an identity of volume integrals for the charge density itself.
It does not assume a polar coordinate expansion or the classical harmonic
mean value theorem.
-/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B h : ℝ} {c v x : V₃} {f : V₃ → ℝ}

theorem avg_translate (h : ℝ) (v : V₃) (f : V₃ → ℝ) :
    avg h v f = avg h 0 (fun y => f (y+v)) := by
  unfold avg
  rw [← integral_add_right_eq_self (fun x => rho h v x * f x) v]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [rho, indicator, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]

theorem avg_zero_div (hh : 0 < h)
    (hs : ∀ y ∈ closedBall v h, ContDiffAt ℝ 2 f y)
    (hd : ∀ y ∈ closedBall v h, fluxDiv (gradient f) y = 0) : avg h v f = f v := by
  let H := fun y : V₃ => f (y+v)
  have hm (y : V₃) (hy : ‖y‖ ≤ h) : y+v ∈ closedBall v h := by
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
  have ht (y : V₃) (hy : ‖y‖ ≤ h) : ContDiffAt ℝ 2 H y :=
    (hs (y+v) (hm y hy)).comp y (show ContDiffAt ℝ 2 (fun z => z+v) y by fun_prop)
  have ht' : ContDiffOn ℝ 2 H (closedBall 0 h) :=
    fun y hy => (ht y (mem_closedBall_zero_iff.mp hy)).contDiffWithinAt
  have hc (y : V₃) (hy : ‖y‖ ≤ h) : ContDiffAt ℝ 1 (gradient H) y := by
    let A : StrongDual ℝ V₃ ≃ₗᵢ[ℝ] V₃ := (InnerProductSpace.toDual ℝ V₃).symm
    exact A.contDiff.contDiffAt.comp y ((ht y hy).fderiv_right (m := 1) (by norm_num))
  obtain ⟨_,hl⟩ := ht'.exists_lipschitzOnWith (by norm_num) (convex_closedBall ..)
    (isCompact_closedBall ..)
  obtain ⟨_,_,hF⟩ := controlled_on_ball_of_C1 (measurable_gradient_three H) hc
  have he : gradient H = fun y => gradient f (y+v) := by
    funext y
    simp only [H, gradient, fderiv_comp_add_right]
  have hz : ∀ᵐ y ∂volume.restrict (ball (0:V₃) h), fluxDiv (gradient H) y = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [he, ← hd (y+v) (hm y (mem_ball_zero_iff.mp hy).le)]
    simp only [fluxDiv, fderiv_comp_add_right]
  rw [avg_translate]
  simpa only [H,zero_add] using (Mean.centered hh hF (.of_forall (fun _ => rfl)) hz hl)

theorem avg_harmonic (hh : 0 < h)
    (hf : InnerProductSpace.HarmonicOnNhd f (closedBall v h)) : avg h v f = f v :=
  avg_zero_div hh (fun y hy => (hf y hy).1)
    fun y hy => harmonic_gradient_div (hf y hy) (EuclideanSpace.basisFun (Fin 3) ℝ)

theorem avg_regKernel (hh : 0 < h) (hc : ‖c‖ < B) (hv : ‖v‖ + h < B) :
    avg h v (fun y => regKernel B y c) = regKernel B v c := by
  refine avg_harmonic (f := fun y => regKernel B y c) hh ?_
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  exact regKernel_harmonic hc (by linarith [norm_sub_norm_le y v])

theorem inv_dist_zero_div (hx : x ≠ c) :
    fluxDiv (gradient (fun y => ‖y-c‖⁻¹)) x = 0 := by
  let k := ‖x-c‖ / 2
  have hp : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hk : 0 < k := by unfold k; positivity
  have hkx : k < ‖x-c‖ := by unfold k; linarith
  have he : gradient (fun y => ‖y-c‖⁻¹) =ᶠ[𝓝 x] newtField k c := by
    have hc : Continuous (fun y : V₃ => ‖y-c‖) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hkx)] with y hy
    have hy' : k < ‖y-c‖ := hy
    have hn : y ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (hk.trans hy'))
    have ht := newtField_gradient hk hn hy'.ne'
    have hfunc : (fun z => ‖z-c‖⁻¹) =ᶠ[𝓝 y] (fun z => shellNewton k ‖z-c‖) := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hy')] with z hz
      exact (one_div _).symm.trans (shellNewton_outside hk (le_of_lt hz)).symm
    exact (ht.congr_of_eventuallyEq hfunc).gradient
  rw [show fluxDiv (gradient (fun y => ‖y-c‖⁻¹)) x = fluxDiv (newtField k c) x by
    unfold fluxDiv; rw [he.fderiv_eq]]
  rw [(newtField_diff_div hk hx hkx.ne').2, ite_eq_right (not_lt.mpr hkx.le)]

theorem avg_inv_dist (hh : 0 < h) (hd : h < ‖v-c‖) :
    avg h v (fun x => ‖x-c‖⁻¹) = ‖v-c‖⁻¹ := by
  have hn (x : V₃) (hx : x ∈ closedBall v h) : x ≠ c := by
    intro he
    subst x
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
    exact hd.not_ge hx
  refine avg_zero_div (f := fun x => ‖x-c‖⁻¹) hh ?_ (fun x hx => inv_dist_zero_div (hn x hx))
  intro x hx
  have hc : ContDiffAt ℝ 2 (fun y => y-c) x := by fun_prop
  have hp := sub_ne_zero.mpr (hn x hx)
  exact (hc.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)

end Neumann
