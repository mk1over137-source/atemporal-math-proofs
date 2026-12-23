module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import OnePole

@[expose] public section

/-!
# Combining the calibrated estimates at two separated poles

Negate the test function and exchange the poles for the lower endpoint.
This exchanges the cone slacks and preserves the squared derivative of
the residual. The disjoint localized energies are bounded by its total
energy, leaving the offset correction nonnegative.
-/

open Set Metric Filter MeasureTheory
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem disjoint_pole_energy {L B : ℝ} {v w : V} {g : V → ℝ} {K : ℝ≥0}
    (hv : ‖v‖ + L < B) (hw : ‖w‖ + L < B) (hd : 2*L ≤ dist v w)
    (hg : LipschitzOnWith K g (closedBall 0 B)) :
    3/(4*Real.pi) * (∫ x in ball v L, ‖fderiv ℝ g x‖^2) +
      3/(4*Real.pi) * (∫ x in ball w L, ‖fderiv ℝ g x‖^2) ≤ dirichlet B g := by
  have hv' : ball v L ⊆ ball (0 : V) B :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hw' : ball w L ⊆ ball (0 : V) B :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hdisj : Disjoint (ball v L) (ball w L) := ball_disjoint_ball (by linarith)
  have hi : IntegrableOn (fun x => ‖fderiv ℝ g x‖^2) (ball (0 : V) B) := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (((measurable_fderiv ℝ g).norm.pow_const 2).aestronglyMeasurable) ((K:ℝ)^2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall) hg) 2
  rw [← mul_add, ← setIntegral_union hdisj measurableSet_ball
    (hi.mono_set hv') (hi.mono_set hw'), dirichlet]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (union_subset hv' hw')))
    (by positivity)

theorem two_poles {n : ℕ} {a c v w : V} {B b h L M η : ℝ} {f : V → ℝ}
    (hh : 0 < h) (hl : h < L) (hB : b + L < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hd : 2*L ≤ dist v w) (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (he : f v - f w = gap (offset B b) h) (ha : ‖a‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hη : 0 ≤ η) (hsmall : 3*((n:ℝ)+5)*M*h^2 ≤ 2)
    (ht : ∀ x : V, ‖x‖ < h → |smoothPart B v w (x+v) - smoothPart B v w v + ⟪a,x⟫_ℝ| ≤ η*h)
    (hu : ∀ x : V, ‖x‖ < h → |smoothPart B w v (x+w) - smoothPart B w v w + ⟪c,x⟫_ℝ| ≤ η*h) :
    cost (offset B b) h + (3*(1-2*h^3/L^3-3/((n:ℝ)+2))*(‖a‖^2+‖c‖^2) -
      12*((n:ℝ)+5)*M*η)*h^7 ≤ dirichlet B f := by
  have hvL : ‖v‖ + L < B := by linarith
  have hwL : ‖w‖ + L < B := by linarith
  have hvh : ‖v‖ + h < B := by linarith
  have hwh : ‖w‖ + h < B := by linarith
  have hsep : 2*h ≤ dist v w := by linarith
  have hsep' : 2*h ≤ dist w v := by rwa [dist_comm]
  have h₁ := one_pole hh hl hvL hwh hsep hf ha hη hsmall ht
  have h₂ := one_pole hh hl hwL hvh hsep' hf.neg hc hη hsmall hu
  have hs : upperSlack h w (-f) = lowerSlack h w f := by
    simp only [upperSlack, lowerSlack, Pi.neg_apply, neg_sub_neg]
  have ht' : -f - pairTrial B h w v = -(f - pairTrial B h v w) := by
    funext x
    simp only [Pi.sub_apply, Pi.neg_apply, pairTrial, dipole]
    ring
  simp only [hs, ht', fderiv_neg, norm_neg] at h₂
  obtain ⟨K,htrial⟩ := pairTrial_lipschitz hh hvh hwh
  have hres : LipschitzOnWith (1+K) (f - pairTrial B h v w) (closedBall 0 B) := hf.sub htrial
  have hsum := disjoint_pole_energy hvL hwL hd hres
  have hnonneg := (energy_calibration_nonneg hh (by linarith : b+h < B) hv hw hsep hf).1
  rw [energy_calibration hh hvh hwh hsep hf he]
  linarith only [h₁,h₂,hsum,hnonneg]

end Neumann
