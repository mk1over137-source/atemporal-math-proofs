module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import Quadratic

@[expose] public section

/-!
# Energy splitting for a trial with exact conical cores

Testing the dipole against any Lipschitz function whose two cores are
cones evaluates the cross term using just the first radial moment.
The central gap of the antipodal trial makes the cross term equal
to the energy of the trial itself.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace NNReal
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {b B h : ℝ} {v : V} {f g e : V → ℝ} {K L : ℝ≥0}

theorem cone_averages (hh : 0 < h)
    (hp : ∀ x, dist x v ≤ h → f x = trial B h v v - dist x v)
    (hm : ∀ x, dist x (-v) ≤ h → f x = trial B h v (-v) + dist x (-v)) :
    avg h v f - avg h (-v) f =
      trial B h v v - trial B h v (-v) - 4*h/3 := by
  have h₁ : EqOn f (fun x => trial B h v v - ‖x-v‖) (ball v h) := by
    intro x hx
    simpa only [dist_eq_norm] using hp x (mem_ball.mp hx).le
  have h₂ : EqOn f (fun x => trial B h v (-v) + ‖x-(-v)‖) (ball (-v) h) := by
    intro x hx
    simpa only [dist_eq_norm] using hm x (mem_ball.mp hx).le
  rw [avg_congr h₁, avg_congr h₂,
    avg_sub continuousOn_const (by fun_prop), avg_add continuousOn_const (by fun_prop),
    avg_const hh, avg_const hh, avg_norm hh, avg_norm hh]
  ring

theorem ball_fdiff (hf : LipschitzOnWith K f (closedBall 0 B)) :
    ∀ᵐ x ∂packVolume.restrict (ball (0 : V) B), DifferentiableAt ℝ f x := by
  rw [packVolume, Measure.restrict_smul]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (hf.ae_differentiableWithinAt_of_mem (μ := volume))] with x hx hd
  exact (hd (ball_subset_closedBall hx)).differentiableAt
    (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)

theorem ball_sub_energy (hf : LipschitzOnWith K f (closedBall 0 B))
    (hg : LipschitzOnWith L g (closedBall 0 B)) :
    dirichlet B (f - g) = dirichlet B f - 2 * pairing B g f + dirichlet B g := by
  have mf := ball_gradient_memLp hf
  have mg := ball_gradient_memLp hg
  have he : gradient (f-g) =ᵐ[packVolume.restrict (ball (0 : V) B)] gradient f - gradient g := by
    filter_upwards [ball_fdiff hf, ball_fdiff hg] with x hx hy
    simp only [gradient, fderiv_sub hx hy, map_sub, Pi.sub_apply]
  have ms := (memLp_congr_ae he).mpr (mf.sub mg)
  have hLp : ms.toLp (gradient (f-g)) = mf.toLp (gradient f) - mg.toLp (gradient g) := by
    apply Lp.ext
    filter_upwards [ms.coeFn_toLp, mf.coeFn_toLp, mg.coeFn_toLp, he,
      Lp.coeFn_sub (mf.toLp _) (mg.toLp _)] with x hs hfx hgx heq hsub
    rw [hs, hsub, Pi.sub_apply, hfx, hgx, heq, Pi.sub_apply]
  rw [← ball_gradient_energy ms, hLp, norm_sub_sq_real, real_inner_comm,
    ball_gradient_pairing mg mf, ball_gradient_energy mf, ball_gradient_energy mg]

theorem trial_pairing (hh : 0 < h) (hv : ‖v‖ = b) (hhb : h ≤ b) (hB : b+h < B)
    (hf : LipschitzOnWith K f (closedBall 0 B))
    (hp : ∀ x, dist x v ≤ h → f x = trial B h v v - dist x v)
    (hm : ∀ x, dist x (-v) ≤ h → f x = trial B h v (-v) + dist x (-v)) :
    pairing B (trial B h v) f = cost (offset B b) h := by
  have hg := (exact_green hh (by rw [hv]; exact hB : ‖v‖+h < B)
    (by rw [norm_neg, hv]; exact hB : ‖-v‖+h < B)).2 f hf
  have hbB : b < B := by linarith
  rw [cone_averages hh hp hm, trial_gap hbB hv hh hhb] at hg
  calc
    _ = h^2 * pairing B (dipole B h v (-v)) f := by
      change pairing B (h^2 • dipole B h v (-v)) f = _
      simp only [pairing, gradient, fderiv_const_smul_field, Pi.smul_apply,
        map_smul, real_inner_smul_left, integral_const_mul]
      ring
    _ = _ := by rw [hg, cost, gap]; ring

theorem cone_energy_split (hv : ‖v‖ = b) (hh : 0 < h) (hhb : h ≤ b) (hB : b+h < B)
    (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |(trial B h v + e) x - (trial B h v + e) y| ≤ dist x y)
    (hp : ∀ x, dist x v ≤ h → (trial B h v + e) x = trial B h v v - dist x v)
    (hm : ∀ x, dist x (-v) ≤ h → (trial B h v + e) x = trial B h v (-v) + dist x (-v)) :
    dirichlet B (trial B h v + e) = cost (offset B b) h + dirichlet B e := by
  have hf : LipschitzOnWith 1 (trial B h v + e) (closedBall 0 B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [mem_closedBall, dist_zero_right] at hx hy
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hl x y hx hy
  obtain ⟨k,hk⟩ := (exact_green hh (by rw [hv]; exact hB : ‖v‖+h < B)
    (by rw [norm_neg, hv]; exact hB : ‖-v‖+h < B)).1
  have ht : LipschitzOnWith ⟨h^2*k, by positivity⟩ (trial B h v) (closedBall 0 B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hd := hk.dist_le_mul x hx y hy
    change dist (h^2 * dipole B h v (-v) x) (h^2 * dipole B h v (-v) y) ≤ h^2*k * dist x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg h), ← Real.dist_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg h)
  have hs := ball_sub_energy hf ht
  rw [add_sub_cancel_left, trial_pairing hh hv hhb hB hf hp hm,
    trial_dirichlet_of_green real_green hv hh hhb hB, trial_cost (by linarith) hv hh hhb] at hs
  linarith only [hs]

end Neumann
