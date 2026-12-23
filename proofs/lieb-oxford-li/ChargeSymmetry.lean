module
-- mk1over137-source · ORCID https://orcid.org/0009-0008-0270-2045
public import ExactGreen

@[expose] public section

/-!
# Evaluation of the dipole energy by reciprocity

Test the weak Green formula for radius h against the dipole for radius k ≤ h,
then interchange the tests. The correction at each center is independent of
the radius and cancels in the difference. Outside the opposing core the two
Newton potentials are also identical. This avoids any assumption about the
average of a harmonic function against the ball charge.
-/

open MeasureTheory Metric Real Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)

theorem pairing_symm (B : ℝ) (U f : V₃ → ℝ) : pairing B U f = pairing B f U := by
  unfold pairing
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_comm _ _

theorem pairing_diag (B : ℝ) (f : V₃ → ℝ) : pairing B f f = dirichlet B f := by
  unfold pairing dirichlet
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change ⟪gradient f x, gradient f x⟫_ℝ = ‖fderiv ℝ f x‖^2
  rw [real_inner_self_eq_norm_sq, gradient, LinearIsometryEquiv.norm_map]

private theorem shell_continuous {k : ℝ} (hk : 0 < k) (v : V₃) :
    Continuous (fun x => shellNewton k ‖x-v‖) := by
  have hl : LipschitzWith 1 (fun x : V₃ => k^2 * shellNewton k ‖x-v‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    refine (shellNewton_scaled_lipschitz hk (norm_nonneg _) (norm_nonneg _)).trans ?_
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x-v) (y-v)
  have hc := hl.continuous.const_mul ((k^2)⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ (show k^2 ≠ 0 by positivity), one_mul] using hc

private theorem charge_in_ball {B h : ℝ} {v : V₃} (hv : ‖v‖+h < B) :
    closedBall v h ⊆ closedBall 0 B := by
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  linarith

theorem avg_lip_on {B h : ℝ} {v : V₃} {f : V₃ → ℝ} {K : ℝ≥0}
    (hh : 0 < h) (hv : ‖v‖+h < B) (hf : LipschitzOnWith K f (closedBall 0 B)) :
    |avg h v f - f v| ≤ 2*(K:ℝ)*h/3 := by
  have hsub := charge_in_ball hv
  apply avg_lip hh (hf.continuousOn.mono hsub)
  intro x hx
  rw [← Real.dist_eq, ← dist_eq_norm]
  exact hf.dist_le_mul x (hsub (ball_subset_closedBall hx)) v
    (hsub (mem_closedBall_self hh.le))

theorem avg_tendsto {B h : ℝ} {v : V₃} {f : V₃ → ℝ} {K : ℝ≥0}
    (hh : 0 < h) (hv : ‖v‖+h < B) (hf : LipschitzOnWith K f (closedBall 0 B)) :
    Tendsto (fun k : ℝ => avg k v f) (𝓝[>] 0) (𝓝 (f v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun k : ℝ => 2 * (K:ℝ) * k / 3) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun k : ℝ => 2 * (K:ℝ) * k / 3) := by fun_prop
    simpa only [mul_zero, zero_div] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0))
  refine squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT hh] with k hk
  rw [Real.norm_eq_abs]
  exact avg_lip_on hk.1 (by linarith [hk.2]) hf

private theorem change_core {B h k : ℝ} {v w : V₃} (hk : 0 < k)
    (hkh : k ≤ h) (hd : 2*h ≤ dist v w)
    (ch : ContinuousOn (dipole B h v w) (closedBall v h))
    (ck : ContinuousOn (dipole B k v w) (closedBall v h)) :
    avg h v (dipole B k v w) - avg h v (dipole B h v w) =
      (2/h - 2*k/(3*h^2)) - (2/h - 2*h/(3*h^2)) := by
  have hh := hk.trans_le hkh
  rw [← avg_sub ck ch, ← avg_shellNewton hk hkh v, ← avg_shellNewton hh le_rfl v,
    ← avg_sub (shell_continuous hk v).continuousOn (shell_continuous hh v).continuousOn]
  apply avg_congr
  intro x hx
  have hdx : h ≤ ‖x-w‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_left v w x, mem_ball.mp hx]
  simp only [dipole, smearedPotential]
  rw [shellNewton_outside hk (hkh.trans hdx), shellNewton_outside hh hdx]
  ring


private theorem change_core_of_green (hG : ExactGreen) {B h k : ℝ} {v w : V₃}
    (hk : 0 < k) (hkh : k ≤ h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hd : 2*h ≤ dist v w) :
    avg h v (dipole B k v w) - avg h v (dipole B h v w) =
      (2/h - 2*k/(3*h^2)) - (2/h - 2*h/(3*h^2)) := by
  have hh := hk.trans_le hkh
  obtain ⟨_,hlh⟩ := (hG hh hv hw).1
  obtain ⟨_,hlk⟩ := (hG hk (show ‖v‖+k < B by linarith) (show ‖w‖+k < B by linarith)).1
  exact change_core hk hkh hd (hlh.continuousOn.mono (charge_in_ball hv))
    (hlk.continuousOn.mono (charge_in_ball hv))

theorem avg_dipole_swap (B h k : ℝ) (v w x : V₃) :
    avg h x (dipole B k w v) = -avg h x (dipole B k v w) := by
  have he : dipole B k w v = fun z => -dipole B k v w z := by
    ext z
    simp only [dipole, neg_sub]
  rw [he, avg, avg]
  simp_rw [mul_neg, integral_neg, mul_neg]

theorem dipole_center_gap {B h : ℝ} {v w : V₃} (hh : 0 < h) (hd : 2*h ≤ dist v w) :
    dipole B h v w v - dipole B h v w w =
      4/h - 2/dist v w + regularPair B v w := by
  have hd' : h ≤ dist v w := by linarith
  unfold dipole smearedPotential regularPair
  rw [sub_self, sub_self, norm_zero, shellNewton_inside hh le_rfl hh.le, ← dist_eq_norm,
    ← dist_eq_norm, dist_comm w v, shellNewton_outside hh hd']
  have hs : (2*h - 0)/h^2 = 2/h := by field_simp; ring
  rw [hs]
  ring

theorem dipole_reciprocity (hG : ExactGreen) {B h k : ℝ} {v w : V₃}
    (hk : 0 < k) (hkh : k ≤ h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B) :
    avg k v (dipole B h v w) - avg k w (dipole B h v w) =
      avg h v (dipole B k v w) - avg h w (dipole B k v w) := by
  have hh := hk.trans_le hkh
  obtain ⟨⟨_,hlh⟩,hgh⟩ := hG hh hv hw
  obtain ⟨⟨_,hlk⟩,hgk⟩ := hG hk (show ‖v‖+k < B by linarith) (show ‖w‖+k < B by linarith)
  have he := pairing_symm B (dipole B k v w) (dipole B h v w)
  rw [hgk _ hlh, hgh _ hlk] at he
  exact mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) he

theorem dipole_mean_eq (hG : ExactGreen) {B h : ℝ} {v w : V₃}
    (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B) (hd : 2*h ≤ dist v w) :
    avg h v (dipole B h v w) - avg h w (dipole B h v w) = interaction B h v w := by
  obtain ⟨_,hlh⟩ := (hG hh hv hw).1
  have hlim := (avg_tendsto hh hv hlh).sub (avg_tendsto hh hw hlh)
  let F := fun k : ℝ => avg h v (dipole B h v w) - avg h w (dipole B h v w) +
    2*((2/h - 2*k/(3*h^2)) - (2/h - 2*h/(3*h^2)))
  have hcont : Continuous F := by unfold F; fun_prop
  have hlim' : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have he : dipole B h v w v - dipole B h v w w = F 0 := by
    apply tendsto_nhds_unique hlim
    refine hlim'.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hh] with k hk
    rw [dipole_reciprocity hG hk.1 hk.2 hv hw]
    have hv' := change_core_of_green hG hk.1 hk.2 hv hw hd
    have hw' := change_core_of_green hG hk.1 hk.2 hw hv (by rw [dist_comm]; exact hd)
    rw [avg_dipole_swap B h k v w, avg_dipole_swap B h h v w] at hw'
    unfold F
    linarith only [hv',hw']
  rw [dipole_center_gap hh hd] at he
  rw [interaction_eq hh hd]
  unfold F at he
  have haux : 2*((2/h - 2*0/(3*h^2)) - (2/h - 2*h/(3*h^2))) = 4/(3*h) := by
    field_simp
    ring
  rw [haux] at he
  linarith only [he, show 4/h = 8/(3*h) + 4/(3*h) by field_simp; ring]

theorem realGreen_of_exactGreen (hG : ExactGreen) : RealGreen := by
  intro B h v w hh hv hw hd
  obtain ⟨⟨K, hl⟩, hg⟩ := hG hh hv hw
  refine ⟨⟨K,hl⟩, ?_, ?_⟩
  · rw [← pairing_diag, hg _ hl, dipole_mean_eq hG hh hv hw hd]
  · intro f L hL hf
    have hlip : LipschitzOnWith (NNReal.mk L hL.le) f (closedBall 0 B) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Real.dist_eq, NNReal.coe_mk]
      exact hf x y (by simpa [mem_closedBall] using hx) (by simpa [mem_closedBall] using hy)
    rw [hg f hlip]
    have hv' := avg_lip_on hh hv hlip
    have hw' := avg_lip_on hh hw hlip
    simp only [NNReal.coe_mk] at hv' hw'
    linarith only [(abs_le.mp hv').1, (abs_le.mp hw').2]

end Neumann
