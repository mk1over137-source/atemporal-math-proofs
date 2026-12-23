module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Boundary
public import Interaction
public import RegularSlope
public import Slope
public import Sharp

@[expose] public section

/-!
# The antipodal test family

The sharpness result takes the Dirichlet energy of this family as a hypothesis.
The center gap and Lipschitz estimate are derived from the explicit potential.
-/
open Filter Topology

namespace Neumann
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Difference of two antipodal smeared potentials scaled by the squared smearing radius. -/
noncomputable def trial (B h : ℝ) (v x : E) : ℝ :=
  h^2 * (smearedPotential B h v x - smearedPotential B h (-v) x)

/-- Coefficient of the quadratic correction to the Lipschitz bound on the trial function. -/
noncomputable def slopeError (B b : ℝ) : ℝ := 4 / b^2 + 2 * regSlope B b

theorem trial_eq (B h : ℝ) (v x : E) :
    trial B h v x = newtonPair h v (-v) x +
      h^2 * (regKernel B x v - regKernel B x (-v)) := by
  unfold trial smearedPotential newtonPair
  simp only [dist_eq_norm]
  ring

theorem opposite_dist {b : ℝ} {v : E} (hv : ‖v‖ = b) : dist v (-v) = 2*b := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hv]
  norm_num

theorem trial_gap {B b h : ℝ} {v : E} (hbB : b < B) (hv : ‖v‖ = b)
    (hh : 0 < h) (hhb : h ≤ b) :
    trial B h v v - trial B h v (-v) = gap (offset B b) h := by
  have hd := opposite_dist hv
  have hb := hh.trans_le hhb
  have hn := newtonPair_center_gap hh v (-v) (by linarith)
  rw [hd] at hn
  have hk := pair_correction_antipodal (hb.trans hbB) hbB hv
  rw [trial_eq, trial_eq, gap, offset, ← hk]
  have he : 2*h^2/(2*b) = 1/b*h^2 := by field_simp
  rw [he] at hn
  linarith only [hn]

theorem trial_lipschitz {B b h : ℝ} {v x y : E} (hbB : b < B) (hv : ‖v‖ = b)
    (hh : 0 < h) (hhb : 4*h ≤ b) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |trial B h v x - trial B h v y| ≤ (1 + slopeError B b * h^2) * dist x y := by
  have hb : 0 < b := by linarith
  have hB := hb.trans hbB
  have hd := opposite_dist hv
  have hn := newtonPair_lipschitz hh v (-v) (by linarith) x y
  rw [hd, show 16*h^2/(2*b)^2 = 4/b^2*h^2 by field_simp; ring] at hn
  have hv' : ‖-v‖ ≤ b := by rw [norm_neg, hv]
  have hk₁ := regKernel_lipschitz hB hbB hx hy hv.le
  have hk₂ := regKernel_lipschitz hB hbB hx hy hv'
  rw [← dist_eq_norm] at hk₁ hk₂
  have hm := (abs_le.mp hn)
  have hm₁ := abs_le.mp hk₁
  have hm₂ := abs_le.mp hk₂
  rw [trial_eq, trial_eq, slopeError, abs_le]
  constructor
  · linarith only [hm.1, mul_le_mul_of_nonneg_left hm₁.1 (sq_nonneg h),
      mul_le_mul_of_nonneg_left hm₂.2 (sq_nonneg h)]
  · linarith only [hm.2, mul_le_mul_of_nonneg_left hm₁.2 (sq_nonneg h),
      mul_le_mul_of_nonneg_left hm₂.1 (sq_nonneg h)]

theorem trial_cost {B b h : ℝ} {v : E} (hbB : b < B) (hv : ‖v‖ = b)
    (hh : 0 < h) (hhb : h ≤ b) :
    3 * h^4 * interaction B h v (-v) = cost (offset B b) h := by
  rw [interaction_antipodal hbB hv hh hhb, cost]
  field_simp

/-- A bound on an antipodal pair for all Lipschitz tests, for small enough
positive gap relative to the prescribed Lipschitz bound. -/
def ValidAt (B : ℝ) (v : E) (energy : (E → ℝ) → ℝ) (A K : ℝ) : Prop :=
  ∀ (f : E → ℝ) (L : ℝ), 0 < L →
    (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y) →
    0 < f v - f (-v) → f v - f (-v) < 4 * L * (B - ‖v‖) →
    (f v - f (-v)) ^ 3 ≤ (A * L + K * (f v - f (-v))) * energy f

theorem sharp_constants {B b A K : ℝ} {v : E} (hb : 0 < b) (hbB : b < B)
    (hv : ‖v‖ = b) (energy : (E → ℝ) → ℝ)
    (hgreen : ∀ᶠ h in 𝓝[>] (0 : ℝ), energy (trial B h v) = 3 * h^4 * interaction B h v (-v))
    (hu : ValidAt B v energy A K) :
    8 ≤ A ∧ (A = 8 → 3 / 4 * offset B b ≤ K) := by
  let Q := offset B b
  let M := slopeError B b
  have sm : ∀ᶠ h in 𝓝[>] (0 : ℝ), 4 * h < b ∧ 0 < 4 + Q * h ∧
      0 < 1 + M * h ^ 2 ∧ gap Q h < 4 * (1 + M * h ^ 2) * (B - b) := by
    have ho : IsOpen {h : ℝ | 4 * h < b ∧ 0 < 4 + Q * h ∧
        0 < 1 + M * h ^ 2 ∧ gap Q h < 4 * (1 + M * h ^ 2) * (B - b)} := by
      simp only [Set.ofPred_and]
      unfold gap
      repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
    exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (by simp [gap]; constructor <;> linarith))
  have hab : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      gap Q h ^ 3 ≤ (A * (1 + M * h ^ 2) + K * gap Q h) * cost Q h := by
    filter_upwards [sm, hgreen, self_mem_nhdsWithin] with h hsm he hh
    change 0 < h at hh
    obtain ⟨hsmall, hq, hl, hgap⟩ := hsm
    have hhb : h ≤ b := by linarith
    have hp : 0 < gap Q h := by unfold gap; nlinarith [mul_pos hh hq]
    have hg := trial_gap hbB hv hh hhb
    rw [trial_cost hbB hv hh hhb] at he
    have hc := hu (trial B h v) (1 + M * h ^ 2) hl
      (fun _ _ hx hy => trial_lipschitz hbB hv hh hsmall.le hx hy)
      (by rw [hg]; exact hp) (by rw [hg, hv]; exact hgap)
    rw [hg, he] at hc
    exact hc
  exact ⟨leading_necessary Q M A K hab, fun hA => correction_necessary Q M K (hA ▸ hab)⟩

end Neumann
