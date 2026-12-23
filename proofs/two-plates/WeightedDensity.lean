-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedRadial
public import WeightedMean

@[expose] public section

/-! # A density correction for the radial minimum principle -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] (S : Shells ι) {K : ℝ≥0} {u : Space n → ℝ}
  {c : Space n} {B r : ℝ}

private theorem density_identity (hu : LipschitzWith K u) (h : ball c r ⊆ ball 0 B) :
    (∫ x in ball c r, fderiv ℝ ((S.weight (n := n)) * u) x (x - c)) =
    radialMoment (S.domain B n) u c r +
      ∫ x in ball c r, ((S.weight (n := n)) * u) x * -⟪S.force x, x - c⟫_ℝ := by
  have hg : Continuous (fun x => ((S.weight (n := n)) * u) x * -⟪S.force x, x - c⟫_ℝ) :=
    (S.cont_weight.mul hu.continuous).mul
      (S.cont_force.inner (continuous_id.sub continuous_const)).neg
  unfold radialMoment
  rw [← integral_add (radial_integrable _ hu c r)
    ((hg.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall)]
  refine setIntegral_congr_ae measurableSet_ball ?_
  filter_upwards [hu.ae_differentiableAt] with x hx
  intro hx'
  have hw : (S.domain B n).w x = S.weight x := indicator_of_mem (h hx') _
  rw [hw, fderiv_mul (S.c1_weight.differentiable one_ne_zero x) hx]
  simp only [add_apply, smul_apply, smul_eq_mul, S.deriv_weight, Pi.mul_apply]
  ring

private theorem density_drift (h : ball c r ⊆ ball 0 B)
    (hu : Continuous u) (hpos : ∀ x ∈ ball c r, 0 ≤ u x) :
    (∫ x in ball c r, ((S.weight (n := n)) * u) x * -⟪S.force x, x - c⟫_ℝ) ≤
      S.A * B * r * ∫ x in ball c r, ((S.weight (n := n)) * u) x := by
  have hg := S.cont_weight.mul hu
  have hd : Continuous (fun x => ((S.weight (n := n)) * u) x * -⟪S.force x, x - c⟫_ℝ) :=
    hg.mul (S.cont_force.inner (continuous_id.sub continuous_const)).neg
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    ((hd.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall)
    (((continuous_const.mul hg).continuousOn.integrableOn_compact
      (isCompact_closedBall c r)).mono_set ball_subset_closedBall) measurableSet_ball ?_
  intro x hx
  have he : ‖S.force x‖ ≤ S.A * B :=
    (S.force_bound x).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp (h hx)).le S.A_nn)
  have hz : ‖x - c‖ ≤ r := by rw [← dist_eq_norm]; exact le_of_lt hx
  rw [mul_comm (S.A * B * r)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (S.weight_nn x) (hpos x hx))
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm ..).trans
    (mul_le_mul he hz (norm_nonneg _) ((norm_nonneg _).trans he)))

/-- A nonnegative function with nonpositive weighted radial moments at
an interior zero vanishes in a neighborhood of that point. -/
theorem Shells.local_zero (hu : LipschitzWith K u) (hc : ‖c‖ < B)
    (h0 : u c = 0) (hnn : ∀ᶠ x in 𝓝 c, 0 ≤ u x)
    (ha : ∀ᶠ r : ℝ in 𝓝[>] 0, radialMoment (S.domain B n) u c r ≤ 0) :
    ∀ᶠ x in 𝓝 c, u x = 0 := by
  have hg : LocallyLipschitz ((S.weight (n := n)) * u) :=
    (show ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) by fun_prop).locallyLipschitz.comp
      (S.c1_weight.locallyLipschitz.prodMk hu.locallyLipschitz)
  obtain ⟨J, t, ht, hl⟩ := hg c
  have hpos : ∀ᶠ x in 𝓝 c, 0 ≤ ((S.weight (n := n)) * u) x :=
    hnn.mono fun x hx => mul_nonneg (S.weight_nn x) hx
  have hm : ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ x in ball c r, fderiv ℝ ((S.weight (n := n)) * u) x (x - c)) ≤
      S.A * B * r * ∫ x in ball c r, ((S.weight (n := n)) * u) x := by
    obtain ⟨δ, hδ, he⟩ := eventually_nhds_iff_ball.mp
      (hnn.and (isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hc)))
    filter_upwards [ha, Ioo_mem_nhdsGT hδ] with r hr hr'
    have hb := ball_subset_ball (x := c) hr'.2.le
    have hs : ball c r ⊆ ball 0 B := fun x hx => (he x (hb hx)).2
    rw [density_identity S hu hs]
    exact (add_le_of_nonpos_left hr).trans
      (density_drift S hs hu.continuous (fun x hx => (he x (hb hx)).1))
  filter_upwards [radial_minimum (K := J) ⟨t, ht, hl⟩ (by simp [h0]) hpos hm] with x hx
  exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'

end Weighted
