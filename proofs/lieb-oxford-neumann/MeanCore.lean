module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import MeanBase

@[expose] public section

/-! The divergence identity for the auxiliary test-field combination. -/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace Mean

variable {h k : ℝ} {f : V₃ → ℝ} {F : V₃ → V₃} {M : ℝ} {g : V₃ → ℝ} {K : ℝ≥0}

theorem avg_equal (hk : 0 < k) (hkh : k ≤ h)
    (hF : Controlled h F M g)
    (hgrad : ∀ᵐ x ∂volume.restrict (ball (0:V₃) h), gradient f x = F x)
    (hdiv : ∀ᵐ x ∂volume.restrict (ball (0:V₃) h), fluxDiv F x = 0)
    (hl : LipschitzWith K f) :
    avg k 0 f = avg h 0 f := by
  have hh := hk.trans_le hkh
  obtain ⟨⟨_,_,hw⟩,hwdiv⟩ := field_spec hh hk
  obtain ⟨_,ht⟩ := test_lip hh hk
  obtain ⟨_,_,hu⟩ := controlled_test hw hl
  obtain ⟨_,_,hv⟩ := controlled_test hF ht
  have hW := sub_fields hu hv
  let W := fun x => f x • field h k x - test h k x • F x
  have hN : ∀ x, ‖x‖ = h → ⟪x,W x⟫_ℝ = 0 := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := test_field_boundary hk hkh hx
    simp [W,h₁,h₂]
  have ha : fluxDiv W =ᵐ[volume.restrict (ball (0:V₃) h)] fun x =>
      rho k 0 x * f x - rho h 0 x * f x := by
    filter_upwards [hu.diff,hv.diff,hF.diff,hw.diff,hwdiv,hgrad,hdiv,
      ae_restrict_of_ae (test_gradient hh hk),
      ae_restrict_of_ae (hl.ae_differentiableAt (μ := volume))]
      with x hud hvd hfd hwd hed heg hez he hdf
    change fluxDiv (fun y => f y • field h k y - test h k y • F y) x = _
    rw [sub_div hud hvd, fluxDiv_smul hdf hwd, fluxDiv_smul he.differentiableAt hfd,
      hed, hez, he.fderiv_apply, ← inner_gradient_left, heg, real_inner_comm]
    ring
  have hi := rho_mul_integrable (h := h) (c := 0) hl.continuous.continuousOn
  have hj := rho_mul_integrable (h := k) (c := 0) hl.continuous.continuousOn
  have hz := ball_flux_zero hh hW ((hj.integrableOn.sub hi.integrableOn).congr ha.symm) hN
  change (∫ x in ball (0:V₃) h, fluxDiv W x) = 0 at hz
  rw [integral_congr_ae ha, integral_sub hj.integrableOn hi.integrableOn,
    integral_test hkh, integral_test (le_refl h)] at hz
  exact congrArg (fun z : ℝ => 1/(4*Real.pi) * z) (sub_eq_zero.mp hz)

theorem centered (hh : 0 < h) (hF : Controlled h F M g)
    (hgrad : ∀ᵐ x ∂volume.restrict (ball (0:V₃) h), gradient f x = F x)
    (hdiv : ∀ᵐ x ∂volume.restrict (ball (0:V₃) h), fluxDiv F x = 0)
    (hl : LipschitzOnWith K f (closedBall 0 h)) :
    avg h 0 f = f 0 := by
  obtain ⟨p,hp,he⟩ := hl.extend_real
  have ha : ∀ᵐ x ∂volume.restrict (ball (0:V₃) h), gradient p x = F x := by
    filter_upwards [hgrad,ae_restrict_mem measurableSet_ball] with x hx hx'
    have heq : f =ᶠ[𝓝 x] p := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, isOpen_ball.mem_nhds hx', he.mono ball_subset_closedBall⟩
    exact heq.gradient_eq.symm.trans hx
  rw [avg_congr (he.mono ball_subset_closedBall), he (mem_closedBall_self hh.le)]
  apply tendsto_nhds_unique (f := fun k : ℝ => avg k (0:V₃) p) (l := 𝓝[>] (0:ℝ)) _
    (avg_tendsto hh (B := 2*h) (by simp; linarith) hp.lipschitzOnWith)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioc_mem_nhdsGT hh] with k hk
  exact (avg_equal hk.1 hk.2 hF ha hdiv hp).symm

end Mean
end Neumann
