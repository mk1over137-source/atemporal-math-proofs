module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Quadratic

@[expose] public section

/-!
A perturbation supported in two balls of radius 3h with Lipschitz bound
K h² costs at most 128 K² h⁷ in normalized Dirichlet energy. We use open
balls of radius 4h for the integral estimate to avoid any boundary issue.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The energy of a localized correction, with no smoothness hypothesis. -/
theorem local_cost {B h K : ℝ} {e : V → ℝ} {v : V} (hh : 0 < h) (hK : 0 ≤ K)
    (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |e x - e y| ≤ K*h^2 * dist x y)
    (hs : ∀ x, 3*h ≤ dist x v → 3*h ≤ dist x (-v) → e x = 0) :
    dirichlet B e ≤ 128 * K^2 * h^7 := by
  let L : ℝ≥0 := ⟨K*h^2, by positivity⟩
  have he : LipschitzOnWith L e (closedBall 0 B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [mem_closedBall, dist_zero_right] at hx hy
    rw [Real.dist_eq]
    exact hl x y hx hy
  let S := ball v (4*h) ∪ ball (-v) (4*h)
  have ms : MeasurableSet S := measurableSet_ball.union measurableSet_ball
  have fs : volume S ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨measure_ball_lt_top, measure_ball_lt_top⟩)).ne
  let F := S.indicator (fun _ : V => (K*h^2)^2)
  have hF : Integrable F volume := (integrableOn_const fs).integrable_indicator ms
  have h0 : 0 ≤ᵐ[volume] F := Eventually.of_forall fun x => by
    change 0 ≤ F x
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hmono : (fun x => ‖fderiv ℝ e x‖ ^ 2) ≤ᵐ[volume.restrict (ball (0 : V) B)] F := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    by_cases hxs : x ∈ S
    · rw [show F x = (K*h^2)^2 from indicator_of_mem hxs _]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitzOn ℝ
        (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall) he) 2
    · simp only [S, mem_union, mem_ball, not_or, not_lt] at hxs
      have hxv : 3*h < dist x v := by linarith [hxs.1]
      have hxw : 3*h < dist x (-v) := by linarith [hxs.2]
      have hz : e =ᶠ[𝓝 x] Function.const V (0 : ℝ) := by
        filter_upwards [(continuous_id.dist (continuous_const (y := v))).continuousAt.eventually
          (Ioi_mem_nhds hxv), (continuous_id.dist (continuous_const (y := -v))).continuousAt.eventually
          (Ioi_mem_nhds hxw)] with y hyv hyw
        exact hs y (le_of_lt hyv) (le_of_lt hyw)
      rw [hz.fderiv_eq, fderiv_const]
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hint := integral_mono_of_nonneg
    (Eventually.of_forall (fun x => sq_nonneg ‖fderiv ℝ e x‖)) hF.integrableOn hmono
  have hvol (u : V) : volume.real (ball u (4*h)) = (4*h)^3 * (Real.pi*4/3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have hu := measureReal_union_le (μ := volume) (ball v (4*h)) (ball (-v) (4*h))
  rw [hvol, hvol] at hu
  have hall := hint.trans (setIntegral_le_integral hF h0)
  unfold F at hall
  rw [integral_indicator_const _ ms, smul_eq_mul] at hall
  unfold dirichlet
  refine (mul_le_mul_of_nonneg_left
    (hall.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))) (by positivity : 0 ≤ 3/(4*Real.pi))).trans ?_
  field_simp
  ring_nf
  exact le_rfl
end Neumann
