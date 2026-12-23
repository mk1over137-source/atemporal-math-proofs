-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedFluxMean
public import WeightedHarmonic

@[expose] public section

/-! # Flux signs on the outer and core spheres -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {δ : ℝ} {p e x : Space n}

/-- Outward flux on a sphere parametrized by its unit directions. -/
def surface (p : Space n) (R : ℝ) (F : Space n → Space n) : ℝ :=
  R ^ (n - 1) * ∫ w : sphere (0 : Space n) 1,
    ⟪F (p + R • (w : Space n)), (w : Space n)⟫_ℝ ∂volume.toSphere

/-- A positive bound for the core jump per unit error in the trace. -/
def surfaceConst (n : ℕ) (δ : ℝ) : ℝ :=
  1 + (n : ℝ) * (volume : Measure (Space n)).toSphere.real univ / δ

theorem surfaceConst_pos (n : ℕ) (hδ : 0 < δ) : 0 < surfaceConst n δ := by
  unfold surfaceConst
  positivity

variable {r t R : ℝ} {u : Space n → ℝ}

/-- The flux at any concentric outer sphere has nonpositive pairing with
the shifted solution, by angular order and the zero mean flux. -/
theorem surface_outer (hn : 1 ≤ n) (hr : 0 ≤ r) (ht : 0 ≤ t) (hd : 0 < δ)
    (hR : r + δ < R) (he : ‖e‖ = 1) (ho : Ordered r t e u) (hu : Continuous u) (s : ℝ) :
    surface 0 R (fun x => (u x - s) • dipoleField δ (r • e) e x) ≤ 0 := by
  have hrR := (lt_add_of_pos_right r hd).trans hR
  have hpos := hr.trans_lt hrR
  have hv : Ordered r t e (fun x => u x - s) :=
    fun c hc x y hx hy => sub_le_sub_right (ho c hc x y hx hy) s
  have h := dipoleFlux_integral_nonpos hn hr ht hrR he hv (hu.sub continuous_const)
  apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hpos.le _)
  apply nonpos_of_mul_nonpos_right _ hpos
  rw [← integral_const_mul]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards with w
  have hx : ‖R • (w : Space n)‖ = R := by
    rw [norm_smul_of_nonneg hpos.le, norm_eq_of_mem_sphere, mul_one]
  have hp : δ < ‖R • (w : Space n) - r • e‖ := by
    apply lt_of_lt_of_le _ (norm_sub_norm_le ..)
    rw [hx, norm_smul_of_nonneg hr, he, mul_one]
    linarith only [hR]
  have hφ := dipole_radial hr hrR he (by linarith only [hR] : δ < R - r) hx
  rw [dipole_outer hd hp, real_inner_smul_right] at hφ
  rw [zero_add, real_inner_smul_left, ← hφ]
  ring

private theorem core_jump (hd : 0 < δ) (p e : Space n) (w : sphere (0 : Space n) 1)
    (v : ℝ) :
    ⟪v • ((δ ^ n)⁻¹ • e), (w : Space n)⟫_ℝ -
      ⟪v • dipoleField δ p e (p + δ • (w : Space n)), (w : Space n)⟫_ℝ =
        n / δ ^ n * (v * ⟪(w : Space n), e⟫_ℝ) := by
  simp only [dipoleField, add_sub_cancel_left, norm_smul_of_nonneg hd.le,
    norm_eq_of_mem_sphere, mul_one, max_self, real_inner_smul_left, inner_sub_left,
    real_inner_self_eq_norm_sq, one_pow, pow_add]
  field_simp
  ring

private theorem jump_scale (hn : 1 ≤ n) (hd : 0 < δ) {η m : ℝ} (hη : 0 < η) :
    δ ^ (n - 1) * ((n / δ ^ n * η) * m) ≤ (1 + n * m / δ) * η := by
  have he : δ ^ (n - 1) * δ = δ ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [← he, add_mul]
  refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
  field_simp

/-- The jump term across the regularization sphere is bounded by the
uniform deviation from the high plate value. -/
theorem surface_inner (hn : 1 ≤ n) (hd : 0 < δ) (he : ‖e‖ = 1) (hu : Continuous u)
    {s η : ℝ} (hη : 0 < η) (hh : ∀ x, ‖x - p‖ = δ → |u x - s| ≤ η) :
    surface p δ (fun x => (u x - s) • ((δ ^ n)⁻¹ • e)) -
      surface p δ (fun x => (u x - s) • dipoleField δ p e x) ≤ surfaceConst n δ * η := by
  let X := fun w : sphere (0 : Space n) 1 => p + δ • (w : Space n)
  have hi (F : Space n → Space n) (hF : Continuous F) : Integrable
      (fun w : sphere (0 : Space n) 1 => ⟪(u (X w) - s) • F (X w), (w : Space n)⟫_ℝ)
      volume.toSphere := by
    have hc : Continuous X := by unfold X; fun_prop
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have h₁ := hi (fun _ => (δ ^ n)⁻¹ • e) continuous_const
  have h₂ := hi _ (dipoleField_locallyLipschitz hd p e).continuous
  unfold surface surfaceConst
  rw [← mul_sub, ← integral_sub h₁ h₂]
  refine le_trans ?_ (jump_scale hn hd hη)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with w
  have hx : ‖X w - p‖ = δ := by
    rw [show X w = p + δ • (w : Space n) from rfl,
      add_sub_cancel_left, norm_smul_of_nonneg hd.le, norm_eq_of_mem_sphere, mul_one]
  have he' := norm_inner_le_norm (𝕜 := ℝ) (w : Space n) e
  rw [he, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at he'
  rw [core_jump hd p e w, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ n / δ ^ n), abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (hh _ hx) he' (abs_nonneg _) hη.le).trans_eq
    (mul_one η)) (by positivity)

end Weighted
