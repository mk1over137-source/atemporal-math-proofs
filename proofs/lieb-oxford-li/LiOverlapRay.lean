module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LiOverlapEnergy
public import LiOverlapCap

@[expose] public section

/-! Yong Li v1, Lemma 6. Integrate the one-dimensional radial estimate over
the cap when given the moving-ball and polar-coordinate data. The assumptions
are per ray, so no measurable choice of a hitting radius is needed. -/
open MeasureTheory Set
noncomputable section
namespace Neumann.YongLi.Overlap

/-- Q is charge as a function of the tangent ball radius. p is the
derivative with respect to volume, evaluated at that same radius. -/
structure Ray (r a z d : ℝ) where
  /-- Cumulative charge along the ray, with derivative given by the radial profile. -/
  Q : ℝ → ℝ
  /-- Nonnegative radial profile on the shell from the initial radius to 5/4. -/
  p : ℝ → ℝ
  cont : ContinuousOn p (Icc r (5/4))
  nonneg : ∀ u ∈ Icc r (5/4), 0 ≤ p u
  deriv_eq : ∀ u ∈ Icc r (5/4), HasDerivAt Q (3*u^2*p u) u
  pos : ∀ u ∈ Icc r (5/4), 0 < Q u
  first : Q r ≤ r^3 + Real.sqrt (6/5)*r^2*a + d
  last : (5/4)^3 - Real.sqrt (6/5)*(5/4)^2*z ≤ Q (5/4)
  shell : (∫ t in r..(5/4), shortfall p t) ≤ 2*z^2

/-- The endpoint lower bound exceeds unit mass for the allowed negative deviation. -/
lemma final_mass {z : ℝ} (hz : z ^ 2 < 1 / 6) :
    1 < (5/4)^3 - Real.sqrt (6/5)*(5/4)^2*z := by
  have h : (Real.sqrt (6/5)*z)^2 < 1/5 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6/5)]
    linarith
  nlinarith only [h, sq_nonneg (Real.sqrt (6/5)*z-1/2)]

/-- A positive corrected gap forces the charge at the initial radius below one. -/
lemma first_mass {r a z d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (he : loss a z d = 0.366 * a + 4 * d / 9 + 2 * z ^ 2)
    (hr : 0 < r) (hu : r ≤ 1) (hX : 0 < gap (r ^ 3) - loss a z d)
    (D : Ray r a z d) : D.Q r < 1 := by
  have h : Real.sqrt (6/5) * r^2 ≤ 3*0.366 := by
    apply le_trans (b := Real.sqrt (6/5) * 1)
    · gcongr; nlinarith
    · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6/5)]
  rw [gap, he] at hX
  linarith only [D.first, hX, mul_le_mul_of_nonneg_right h ha, hd, sq_nonneg z]

/-- Find a radius of unit charge on an active ray and bound the energy up to that radius from
below. -/
theorem ray_bound {β ξ a z d : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hm : 0 < margin β a z d) (hξ : 1 - margin β a z d < ξ) (hξ1 : ξ ≤ 1)
    (D : Ray (β / ξ) a z d) :
    ∃ R ∈ Icc (β/ξ) (5/4), D.Q R = 1 ∧
      27/16 * (margin β a z d - 1 + ξ)^3 ≤ ∫ t in (β/ξ)..R, energy D.Q t := by
  obtain ⟨_,_,hz,_,he,_⟩ := cap_range hβ ha hd hm
  obtain ⟨hr,hu,hs⟩ := cap_shift hβ ha hd hm hξ hξ1
  have hj : 0 < margin β a z d - 1 + ξ := by linarith
  have ht : β/ξ ≤ 5/4 := by linarith
  have hc : ContinuousOn D.Q (Icc (β/ξ) (5/4)) :=
    fun t h => (D.deriv_eq t h).continuousAt.continuousWithinAt
  have hdq : MonotoneOn D.Q (Icc (β/ξ) (5/4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) hc ?_ ?_
    · exact fun t h => (D.deriv_eq t (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro t h
      rw [(D.deriv_eq t (interior_subset h)).deriv]
      have := D.nonneg t (interior_subset h)
      positivity
  obtain ⟨R, hR, hR'⟩ := intermediate_value_Icc ht hc
    (show (1:ℝ) ∈ Icc (D.Q (β/ξ)) (D.Q (5/4)) from
      ⟨(first_mass ha hd he hr hu (hj.trans_le hs) D).le, (final_mass hz).le.trans D.last⟩)
  refine ⟨R,hR,hR',?_⟩
  have sub : Icc (β/ξ) R ⊆ Icc (β/ξ) (5/4) := Icc_subset_Icc le_rfl hR.2
  have hsf : ContinuousOn (shortfall D.p) (Icc (β/ξ) (5/4)) := by
    have := D.cont
    unfold shortfall
    fun_prop
  have hs' : (∫ t in (β/ξ)..R, shortfall D.p t) ≤ 2*z^2 := by
    refine (intervalIntegral.integral_mono_interval le_rfl hR.1 hR.2
      (Filter.Eventually.of_forall (fun t => ?_)) (hsf.intervalIntegrable_of_Icc ht)).trans D.shell
    unfold shortfall
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj.le hs 3)
    (by norm_num : (0:ℝ) ≤ 27/16)) ?_
  refine (radius_lower hr hu ha hd he D.first (hj.trans_le hs)).trans ?_
  exact radial_integral hr hR.1 (D.cont.mono sub) (fun t h => D.nonneg t (sub h))
    (fun t h => D.deriv_eq t (sub h)) (fun t h => ⟨D.pos t (sub h),
      (hdq (sub h) hR h.2).trans_eq hR'⟩) hR' hs'

/-- The needed angular projection after dropping tangential derivatives.
F is the unnormalized azimuthal mean of the per-direction energy, with
density 1/2 in the cosine variable accounted for together with 3/6 below. -/
theorem cap_integral {F : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hi : IntervalIntegrable F volume (1 - m) 1)
    (hf : ∀ ξ ∈ Ioo (1 - m) 1, 27 / 16 * (m - 1 + ξ) ^ 3 ≤ F ξ) :
    27/256*m^4 ≤ 1/4 * ∫ ξ in (1-m)..1, F ξ := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : 1-m ≤ 1)
    ((by fun_prop : Continuous fun ξ : ℝ => 27/16*(m-1+ξ)^3).intervalIntegrable _ _) hi hf
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left
    (fun t : ℝ => t^3), integral_pow] at h
  norm_num at h
  linarith only [h]

end Neumann.YongLi.Overlap
