module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import SharpGap

@[expose] public section

/-!
# Exact calibration for arbitrary separated pairs

The difference between a test's energy and the stationary cost splits into
the loss in pair interaction, two averaged errors from the supporting cones,
and the squared gradient error against the scaled dipole. The test and the
pair need not be extremal. A square-integrable vector field gives a lower
bound on the last term.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace NNReal
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b h Q : ℝ} {v w : V} {f g : V → ℝ} {K : ℝ≥0} {F G : V → V}

/-- Scaled dipole for any ordered pair in the ball. -/
def pairTrial (B h : ℝ) (v w x : V) := h^2 * dipole B h v w x

/-- The finite part of the separated pair interaction. -/
def pairOffset (B : ℝ) (v w : V) := regularPair B v w - 2 / dist v w

/-- Charge average of the excess above the cone at the higher endpoint. -/
def upperSlack (h : ℝ) (v : V) (f : V → ℝ) :=
  avg h v (fun x => f x - f v + dist x v)

/-- Charge average of the deficit below the cone at the lower endpoint. -/
def lowerSlack (h : ℝ) (v : V) (f : V → ℝ) :=
  avg h v (fun x => f v - f x + dist x v)

theorem slack_eq (hh : 0 < h) (hv : ‖v‖+h < B)
    (hf : LipschitzOnWith K f (closedBall 0 B)) :
    upperSlack h v f = avg h v f - f v + 2*h/3 ∧
    lowerSlack h v f = f v - avg h v f + 2*h/3 := by
  have hc : ContinuousOn f (closedBall v h) := by
    apply hf.continuousOn.mono
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith
  have hn : ContinuousOn (fun x => ‖x-v‖) (closedBall v h) := by fun_prop
  have hk : ContinuousOn (fun _ => f v) (closedBall v h) := continuousOn_const
  simp only [upperSlack, lowerSlack, dist_eq_norm, avg_add (hc.fun_sub hk) hn,
    avg_add (hk.fun_sub hc) hn, avg_sub hc hk, avg_sub hk hc, avg_const hh, avg_norm hh,
    and_self]

theorem slack_nonneg (hh : 0 < h) (hv : ‖v‖+h < B)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) :
    0 ≤ upperSlack h v f ∧ 0 ≤ lowerSlack h v f := by
  obtain ⟨hu,hl⟩ := slack_eq hh hv hf
  have ha := avg_lip_on hh hv hf
  rw [NNReal.coe_one, mul_one, abs_le] at ha
  rw [hu, hl]
  constructor <;> linarith only [ha.1, ha.2]

theorem pairOffset_le (hh : 0 < h) (hB : b+h < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hd : 2*h ≤ dist v w) : pairOffset B v w ≤ offset B b := by
  have hb : 0 < b := by
    rw [dist_eq_norm] at hd
    linarith [norm_sub_le v w]
  have hi := interaction_le hb (by linarith : b < B) hv hw hh hd
  rw [interaction_eq hh hd] at hi
  unfold pairOffset
  linarith only [hi]

theorem pairTrial_lipschitz (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B) :
    ∃ L : ℝ≥0, LipschitzOnWith L (pairTrial B h v w) (closedBall 0 B) := by
  obtain ⟨k,hk⟩ := (exact_green hh hv hw).1
  refine ⟨NNReal.mk (h^2*k) (by positivity), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [pairTrial, pairTrial, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg h),
    ← Real.dist_eq, NNReal.coe_mk, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk.dist_le_mul x hx y hy) (sq_nonneg h)

theorem pairTrial_dirichlet (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hd : 2*h ≤ dist v w) :
    dirichlet B (pairTrial B h v w) = cost (pairOffset B v w) h := by
  change dirichlet B (fun x => h^2 * dipole B h v w x) = _
  rw [dirichlet_scaled, (real_green hh hv hw hd).2.1, interaction_eq hh hd,
    show 8/(3*h) - 2/dist v w + regularPair B v w =
      8/(3*h) + pairOffset B v w by unfold pairOffset; ring, cost]
  field_simp

theorem pairTrial_pairing (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hf : LipschitzOnWith K f (closedBall 0 B)) :
    pairing B (pairTrial B h v w) f = 3*h^2*(avg h v f - avg h w f) := by
  calc
    _ = h^2 * pairing B (dipole B h v w) f := by
      change pairing B (h^2 • dipole B h v w) f = _
      simp only [pairing, gradient, fderiv_const_smul_field, Pi.smul_apply,
        map_smul, real_inner_smul_left, integral_const_mul]
      ring
    _ = _ := by rw [(exact_green hh hv hw).2 f hf]; ring

/-- The identity itself works for any Lipschitz constant and any target offset.
Its three error terms have the desired signs for a unit Lipschitz test at the
maximal offset. -/
theorem energy_calibration (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hd : 2*h ≤ dist v w) (hf : LipschitzOnWith K f (closedBall 0 B))
    (he : f v - f w = gap Q h) :
    dirichlet B f = cost Q h + 3*(Q - pairOffset B v w)*h^4 +
      6*h^2*(upperSlack h v f + lowerSlack h w f) + dirichlet B (f - pairTrial B h v w) := by
  obtain ⟨_,ht⟩ := pairTrial_lipschitz hh hv hw
  rw [ball_sub_energy hf ht, pairTrial_pairing hh hv hw hf,
    pairTrial_dirichlet hh hv hw hd, (slack_eq hh hv hf).1, (slack_eq hh hw hf).2]
  rw [gap] at he
  unfold cost
  linear_combination 6*h^2 * he

theorem dirichlet_nonneg (B : ℝ) (g : V → ℝ) : 0 ≤ dirichlet B g := by
  rw [dirichlet_gradient]
  exact integral_nonneg fun _ => sq_nonneg _

/-- All three remainders are nonnegative independently of the sign of the offset. -/
theorem energy_calibration_nonneg (hh : 0 < h) (hB : b+h < B)
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : 2*h ≤ dist v w)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) :
    0 ≤ 3*(offset B b - pairOffset B v w)*h^4 ∧
    0 ≤ 6*h^2*(upperSlack h v f + lowerSlack h w f) ∧
    0 ≤ dirichlet B (f - pairTrial B h v w) := by
  have hr := sub_nonneg.mpr (pairOffset_le hh hB hv hw hd)
  have hu := (slack_nonneg hh (by linarith : ‖v‖+h < B) hf).1
  have hl := (slack_nonneg hh (by linarith : ‖w‖+h < B) hf).2
  exact ⟨by positivity, by positivity, dirichlet_nonneg _ _⟩

/-- Test the gradient of a scalar function against an arbitrary field.
The volume normalization matches the ball energy throughout. -/
def fieldTest (B : ℝ) (F : V → V) (g : V → ℝ) :=
  2 * (∫ x in ball (0 : V) B, ⟪F x, gradient g x⟫_ℝ ∂packVolume) -
    ∫ x in ball (0 : V) B, ‖F x‖^2 ∂packVolume

private theorem field_inner {μ : Measure V} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    ⟪hF.toLp F, hG.toLp G⟫_ℝ = ∫ x, ⟪F x, G x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hFx hGx
  rw [hFx, hGx]

/-- Exact squared error for the dual test. In particular the field need not be
a gradient and it has no boundary conditions. -/
theorem fieldTest_remainder (hg : LipschitzOnWith K g (closedBall 0 B))
    (hF : MemLp F 2 (packVolume.restrict (ball (0 : V) B))) :
    dirichlet B g = fieldTest B F g +
      ∫ x in ball (0 : V) B, ‖F x - gradient g x‖^2 ∂packVolume := by
  have mg := ball_gradient_memLp hg
  have hsq : ‖hF.toLp F‖^2 = ∫ x in ball (0 : V) B, ‖F x‖^2 ∂packVolume := by
    rw [← real_inner_self_eq_norm_sq, field_inner hF hF]
    simp only [real_inner_self_eq_norm_sq]
  have hs : ‖hF.toLp F - mg.toLp (gradient g)‖^2 =
      ∫ x in ball (0 : V) B, ‖F x - gradient g x‖^2 ∂packVolume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, mg.coeFn_toLp,
      Lp.coeFn_sub (hF.toLp F) (mg.toLp (gradient g))] with x hFx hgx hx
    rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hFx, hgx]
  rw [← hs, norm_sub_sq_real, hsq, field_inner hF mg, ball_gradient_energy mg, fieldTest]
  ring

theorem fieldTest_le (hg : LipschitzOnWith K g (closedBall 0 B))
    (hF : MemLp F 2 (packVolume.restrict (ball (0 : V) B))) :
    fieldTest B F g ≤ dirichlet B g := by
  rw [fieldTest_remainder hg hF]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- Preserve the geometry and cone losses when testing the residual. -/
theorem energy_calibration_dual (hh : 0 < h) (hB : b+h < B)
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : 2*h ≤ dist v w)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) (he : f v - f w = gap (offset B b) h)
    (hF : MemLp F 2 (packVolume.restrict (ball (0 : V) B))) :
    cost (offset B b) h + 3*(offset B b - pairOffset B v w)*h^4 +
      6*h^2*(upperSlack h v f + lowerSlack h w f) +
      fieldTest B F (f - pairTrial B h v w) ≤ dirichlet B f := by
  have hv' : ‖v‖+h < B := by linarith
  have hw' : ‖w‖+h < B := by linarith
  obtain ⟨L,ht⟩ := pairTrial_lipschitz hh hv' hw'
  have hg : LipschitzOnWith (1+L) (f - pairTrial B h v w) (closedBall 0 B) := hf.sub ht
  rw [energy_calibration hh hv' hw' hd hf he]
  exact add_le_add_right (fieldTest_le hg hF) _

theorem energy_calibration_dual_le (hh : 0 < h) (hB : b+h < B)
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : 2*h ≤ dist v w)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) (he : f v - f w = gap (offset B b) h)
    (hF : MemLp F 2 (packVolume.restrict (ball (0 : V) B))) :
    cost (offset B b) h + fieldTest B F (f - pairTrial B h v w) ≤ dirichlet B f := by
  obtain ⟨hr,hs,_⟩ := energy_calibration_nonneg hh hB hv hw hd hf
  exact le_trans (add_le_add_left ((le_add_of_nonneg_right hr).trans
    (le_add_of_nonneg_right hs)) _) (energy_calibration_dual hh hB hv hw hd hf he hF)

end Neumann
