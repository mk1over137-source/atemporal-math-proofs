module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import ChargeSymmetry

@[expose] public section

/-!
## Removing a Newton core from a three-dimensional charge integral

The product of the two inverse distances is locally integrable even when
the centers agree. The sum of their inverse squares provides an L¹
dominating function for all positive regularization radii.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem inv_distance_sq_integrable (h : ℝ) (c y : V) :
    IntegrableOn (fun x => (‖x-y‖⁻¹)^2) (ball c h) := by
  let R := h + dist c y
  have hz : IntegrableOn (fun x : V => (‖x‖⁻¹)^2) (ball (0 : V) R) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun t : ℝ => (t⁻¹)^2)]
    simp only [finrank_euclideanSpace_fin, show (3:ℕ)-1 = 2 by norm_num, smul_eq_mul]
    have heq : EqOn (fun t : ℝ => t^2 * (t⁻¹)^2) (fun _ => (1 : ℝ)) (Ioo 0 R) := by
      intro t ht
      have ht0 := ht.1
      field_simp
    rw [integrableOn_congr_fun heq measurableSet_Ioo]
    exact (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have he : (ball y R).indicator (fun x => (‖x-y‖⁻¹)^2) =
      (fun x => (ball (0:V) R).indicator (fun z => (‖z‖⁻¹)^2) (x-y)) := by
    ext x
    simp [indicator, mem_ball, dist_eq_norm]
  have hi : IntegrableOn (fun x => (‖x-y‖⁻¹)^2) (ball y R) := by
    rw [← integrable_indicator_iff measurableSet_ball, he]
    exact (hz.integrable_indicator measurableSet_ball).comp_sub_right y
  apply hi.mono_set
  intro x hx
  exact (dist_triangle x c y).trans_lt (add_lt_add_left (mem_ball.mp hx) _)

theorem coulomb_integrable (h : ℝ) (c y : V) :
    Integrable (fun x => rho h c x * ‖x-y‖⁻¹) := by
  have hi := IntegrableOn.integrable_indicator (((inv_distance_sq_integrable h c c).add (inv_distance_sq_integrable h c y)).const_mul ((1:ℝ)/h^2)) measurableSet_ball
  have hm : Measurable (rho h c) :=
    (show Measurable (fun x => 2 / (h^2 * ‖x-c‖)) by fun_prop).indicator measurableSet_ball
  refine hi.mono' (by fun_prop) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (rho_nonneg h c x) (by positivity))]
  by_cases hx : x ∈ ball c h
  · rw [rho, indicator_of_mem hx, indicator_of_mem hx]
    change 2 / (h^2 * ‖x-c‖) * ‖x-y‖⁻¹ ≤ 1/h^2 * ((‖x-c‖⁻¹)^2 + (‖x-y‖⁻¹)^2)
    rw [show 2 / (h^2 * ‖x-c‖) * ‖x-y‖⁻¹ = 1/h^2 * (2*‖x-c‖⁻¹*‖x-y‖⁻¹) by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x-c‖⁻¹ - ‖x-y‖⁻¹)])
      (by positivity)
  · simp only [rho, indicator_of_notMem hx, zero_mul, le_rfl]

theorem shell_bound_inv {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    |shellNewton k s| ≤ s⁻¹ := by
  rcases le_total s k with h|h
  · rw [shellNewton_inside hk hs.le h, abs_of_nonneg
      (div_nonneg (by linarith) (sq_nonneg _)), ← one_div, div_le_div_iff₀
        (by positivity) hs]
    nlinarith [sq_nonneg (k-s)]
  · rw [shellNewton_outside hk h, one_div, abs_of_pos (inv_pos.mpr hs)]

theorem shellNewton_cont {k : ℝ} (hk : 0 < k) (v : V) :
    Continuous (fun x => shellNewton k ‖x-v‖) := by
  have hl : LipschitzWith 1 (fun x : V => k^2 * shellNewton k ‖x-v‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    refine (shellNewton_scaled_lipschitz hk (norm_nonneg _) (norm_nonneg _)).trans ?_
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x-v) (y-v)
  have hc := hl.continuous.const_mul ((k^2)⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ (show k^2 ≠ 0 by positivity), one_mul] using hc

theorem shellNewton_limit (h : ℝ) (c y : V) :
    Tendsto (fun k => avg h c (fun x => shellNewton k ‖x-y‖)) (𝓝[>] (0 : ℝ))
      (𝓝 (avg h c (fun x => ‖x-y‖⁻¹))) := by
  have hae : ∀ᵐ x : V, 0 < ‖x-y‖ := by
    simp only [norm_pos_iff, sub_ne_zero]
    rw [ae_iff]
    simp
  unfold avg
  apply tendsto_const_nhds.mul
  apply tendsto_integral_filter_of_dominated_convergence (fun x => rho h c x * ‖x-y‖⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with k hk
    exact (rho_mul_integrable (shellNewton_cont (show 0 < k from hk) y).continuousOn).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with k hk
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rho_nonneg h c x)]
    exact mul_le_mul_of_nonneg_left (shell_bound_inv hk hx) (rho_nonneg h c x)
  · exact coulomb_integrable h c y
  · filter_upwards [hae] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioc_mem_nhdsGT hx] with k hk
    rw [shellNewton_outside hk.1 hk.2, one_div]

theorem shellNewton_exchange (h k : ℝ) (c y : V) :
    avg h c (fun x => shellNewton k ‖x-y‖) =
    avg h y (fun x => shellNewton k ‖x-c‖) := by
  unfold avg
  rw [← integral_sub_left_eq_self (fun x => rho h c x * shellNewton k ‖x-y‖) volume (c+y)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [rho, indicator, mem_ball, dist_eq_norm,
    show c + y - x - c = y - x by abel, show c + y - x - y = c - x by abel,
    norm_sub_rev y x, norm_sub_rev c x]

end Neumann
