module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import GreenWeak
public import NewtonPair
public import ChargeSymmetry

@[expose] public section

/-!
The spherical charge average of a harmonic function. The auxiliary
potential is the difference between two smears at the SAME point with
different radii. Both the potential and its field vanish on the outer
boundary. This yields the mean property directly in Euclidean volume.
-/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace Mean

variable {h k : ℝ} {x : V₃} {F G : V₃ → V₃} {M N : ℝ} {f g : V₃ → ℝ}

lemma sub_fields (hf : Controlled h F M f) (hg : Controlled h G N g) :
    Controlled h (fun x => F x - G x) (M+N) (fun x => f x + g x) := by
  refine ⟨add_nonneg hf.pos hg.pos,
    fun x hx => (norm_sub_le ..).trans (add_le_add (hf.bdd x hx) (hg.bdd x hx)),
    hf.meas.sub hg.meas, hf.ig.add hg.ig, ?_, ?_⟩
  · filter_upwards [hf.lip,hg.lip] with x hfx hgx
    refine ⟨add_nonneg hfx.1 hgx.1, fun y hy => ?_⟩
    rw [sub_sub_sub_comm, add_mul]
    exact (norm_sub_le ..).trans (add_le_add (hfx.2 _ hy) (hgx.2 _ hy))
  · filter_upwards [hf.diff,hg.diff] with x hfx hgx
    exact hfx.sub hgx

lemma sub_div (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    fluxDiv (fun y => F y - G y) x = fluxDiv F x - fluxDiv G x := by
  unfold fluxDiv
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib]

/-- Difference of the Newtonian shell potentials at radii h and k about the origin. -/
def test (h k : ℝ) (x : V₃) := shellNewton h ‖x-0‖ - shellNewton k ‖x-0‖
/-- Difference of the two concentric Newtonian shell fields. -/
def field (h k : ℝ) (x : V₃) := newtField h 0 x - newtField k 0 x

lemma test_lip (hh : 0 < h) (hk : 0 < k) :
    ∃ K : ℝ≥0, LipschitzWith K (test h k) := by
  have hl (r : ℝ) (hr : 0 < r) :
      LipschitzWith ⟨1/r^2, by positivity⟩ (fun x : V₃ => shellNewton r ‖x-0‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [sub_zero,sub_zero, Real.dist_eq,dist_eq_norm]
    have hs := shellNewton_scaled_lipschitz hr (norm_nonneg x) (norm_nonneg y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)] at hs
    change _ ≤ 1/r^2 * ‖x-y‖
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    exact hs.trans (abs_norm_sub_norm_le _ _)
  exact ⟨_, (hl h hh).sub (hl k hk)⟩

lemma test_field_boundary (hk : 0 < k) (hkh : k ≤ h) (hx : ‖x‖ = h) :
    test h k x = 0 ∧ field h k x = 0 := by
  simp only [test, field, newtField, newtCoef, sub_zero, hx, max_eq_right hkh,
    max_self, sub_self, shellNewton_outside (hk.trans_le hkh) le_rfl,
    shellNewton_outside hk hkh, and_self]

lemma test_gradient (hh : 0 < h) (hk : 0 < k) :
    ∀ᵐ x, HasGradientAt (test h k) (field h k x) x := by
  filter_upwards [newtField_ae_regular 0 h, newtField_ae_regular 0 k] with x hx hy
  rw [hasGradientAt_iff_hasFDerivAt, field, map_sub]
  exact (newtField_gradient hh hx.1 hx.2).hasFDerivAt.fun_sub
    (newtField_gradient hk hy.1 hy.2).hasFDerivAt

lemma field_spec (hh : 0 < h) (hk : 0 < k) :
    (∃ m a, Controlled h (field h k) m a) ∧
    (∀ᵐ x ∂volume.restrict (ball 0 h), fluxDiv (field h k) x = rho k 0 x - rho h 0 x) := by
  obtain ⟨_,_,h₁⟩ := newtField_controlled 0 hh hh
  obtain ⟨_,_,h₂⟩ := newtField_controlled 0 hk hh
  refine ⟨⟨_,_, sub_fields h₁ h₂⟩,?_⟩
  filter_upwards [h₁.diff,h₂.diff,ae_restrict_of_ae (newtField_flux 0 hh),
    ae_restrict_of_ae (newtField_flux 0 hk)] with x a b c d
  exact (sub_div a b).trans (by rw [c,d]; ring)

lemma integral_test (hkh : k ≤ h) (f : V₃ → ℝ) :
    (∫ x in ball (0:V₃) h, rho k 0 x * f x) = ∫ x, rho k 0 x * f x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hc : x ∉ ball (0:V₃) k := fun ha => hx (ball_subset_ball hkh ha)
  rw [rho, indicator_of_notMem hc, zero_mul]

end Mean
end Neumann
