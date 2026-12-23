module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportProfile

@[expose] public section

/-!
# Regularity and cancellation of the transport field

The radial cutoff supplies compact support. Local Lipschitz control then gives
the integrable difference bound needed for cancellation of the divergence.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {d R : ℝ} {x : V}

/-- A positive locally Lipschitz real-valued function has a locally Lipschitz reciprocal. -/
lemma ll_inv {f : V → ℝ} (hf : LocallyLipschitz f) (h : ∀ z, 0 < f z) :
    LocallyLipschitz fun z => (f z)⁻¹ := by
  intro z
  obtain ⟨K,s,hs,hKs⟩ := hf z
  have hd : ContDiffAt ℝ 1 (fun a : ℝ => a⁻¹) (f z) :=
    contDiffAt_id.inv (h z).ne'
  obtain ⟨L,t,ht,hLt⟩ := hd.exists_lipschitzOnWith
  exact ⟨L*K, s ∩ f ⁻¹' t, inter_mem hs (hf.continuous.continuousAt ht),
    hLt.comp (hKs.mono inter_subset_left) (fun _ ha => ha.2)⟩

/-- The radial transport field is locally Lipschitz across both transition spheres. -/
lemma field_ll (x : V) (R d : ℝ) : LocallyLipschitz (field x R d) := by
  have h : LocallyLipschitz (fun z : V => ‖z-x‖) := by
    refine LipschitzWith.locallyLipschitz (K := 1) (lipschitzWith_iff_norm_sub_le.mpr ?_)
    intro a b
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (a-x) (b-x)
  have hu : LocallyLipschitz (fun z : V => min (‖z-x‖/R) d) :=
    ((show ContDiff ℝ 1 (fun u : ℝ => u/R) by fun_prop).locallyLipschitz.comp h).min_const _
  have hw := ll_inv ((show ContDiff ℝ 1 (fun u : ℝ => u^3) by fun_prop).locallyLipschitz.comp
    (hu.max_const 1)) (by intro z; simp only [Function.comp_apply]; positivity)
  let f := fun p : ℝ × ℝ => 1/3 - p.1^2*(5*d^2)⁻¹ - mass d/3*p.2
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hg : ContDiff ℝ 1 (fun p : ℝ × V => p.1 • (p.2-x)) := by fun_prop
  unfold field
  simpa only [Function.comp_def,coeff,f,id] using hg.locallyLipschitz.comp
    ((hf.locallyLipschitz.comp (hu.prodMk hw)).prodMk
      (contDiff_id (𝕜 := ℝ) (E := V)).locallyLipschitz)

/-- The divergence integrates to zero for the field weighted by the fourth power of `q`. -/
lemma flux_transport_zero {q : V → ℝ} (hR : 0 < R) (hd : 1 < d)
    (hq : LocallyLipschitz q) (hqd : ∀ᵐ y, DifferentiableAt ℝ q y)
    (hfd : ∀ᵐ y, DifferentiableAt ℝ (field x R d) y) :
    (∫ y, fluxDiv (fun z => q z ^ 4 • field x R d z) y) = 0 := by
  let W := fun z => q z ^ 4 • field x R d z
  have hl : LocallyLipschitz W := by
    simpa only [Function.comp_def, W] using
      (show ContDiff ℝ 1 (fun p : ℝ × V => p.1 ^ 4 • p.2) by fun_prop).locallyLipschitz.comp
        (hq.prodMk (field_ll x R d))
  have hz (y : V) (hy : d*R ≤ ‖y-x‖) : W y = 0 := by
    simp [W,field_zero hR hd hy]
  have hc : HasCompactSupport W := by
    apply HasCompactSupport.intro (isCompact_closedBall x (d*R))
    intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    exact hz y (le_of_not_ge hy)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x (d*R+2)) hl.locallyLipschitzOn
  let g := (closedBall x (d*R+1)).indicator (fun _ => (K:ℝ))
  have hg : Integrable g := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  refine compact_flux_zero (hl.continuous.integrable_of_hasCompactSupport hc) hg
    (Eventually.of_forall fun y z hyz => ?_) ?_
  · change ‖W z - W y‖ ≤ _
    have h₁ := norm_sub_le_norm_sub_add_norm_sub z y x
    have h₂ := norm_sub_le_norm_sub_add_norm_sub y z x
    rw [norm_sub_rev y z] at h₂
    by_cases hy : y ∈ closedBall x (d*R+1)
    · rw [show g y = (K:ℝ) from indicator_of_mem hy _]
      rw [mem_closedBall,dist_eq_norm] at hy
      apply hK.norm_sub_le <;> rw [mem_closedBall, dist_eq_norm] <;> linarith
    · rw [show g y = 0 from indicator_of_notMem hy _]
      rw [mem_closedBall,dist_eq_norm] at hy
      rw [hz z (by linarith), hz y (by linarith)]
      simp
  · filter_upwards [hqd,hfd] with y h₁ h₂ using (h₁.pow 4).smul h₂

end Neumann.Endpoint.Transport
