module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateClosure

@[expose] public section

open scoped NNReal
open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

variable {f g : V → ℝ}

local notation "X" => (ℝ × ℝ) × (ℝ × ℝ)
variable {e : V} {δ r t : ℝ} {P : FlatPenalty} {x : X}

/-- Clamp a trial value between the prescribed lower and upper plate levels. -/
def plateCap (s δ a : ℝ) := max δ (min (s-δ) a)

private theorem cap_lip : LipschitzWith 1 (plateCap s δ) := by
  have hc (z : ℝ) : LipschitzWith 1 (fun _ : ℝ => z) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [dist_nonneg]
  change LipschitzWith 1 (fun a : ℝ => max δ (min (s-δ) a))
  simpa only [id_eq,max_self] using (hc δ).max ((hc (s-δ)).min LipschitzWith.id)

theorem cap_tendsto {c : ℝ} (hc : c ∈ Icc δ (s-δ)) :
    Tendsto (fun n => plateCap s δ ((1+step n)⁻¹*c)) atTop (𝓝 c) := by
  have ha : Tendsto (fun n => (1+step n)⁻¹*c) atTop (𝓝 c) := by
    simpa using ((step_tendsto.const_add 1).inv₀ (by norm_num)).mul_const c
  have hl := (cap_lip (δ := δ) (s := s)).continuous.continuousAt.tendsto.comp ha
  simpa only [Function.comp_def,plateCap,min_eq_right hc.2,max_eq_right hc.1] using hl

theorem ballSmooth_plate {ρ c : ℝ} (hρ : 0 < ρ)
    (h : ∀ z ∈ closedBall v δ, f z = c) (z : V) (hz : dist z v + ρ ≤ δ) :
    ballSmooth ρ f z = c := by
  unfold ballSmooth
  refine (setAverage_congr_fun (μ := volume) (s := ball (0:V) ρ) measurableSet_ball
    (g := fun _ => c) ?_).trans (setAverage_const (measure_ball_pos volume _ hρ).ne'
    measure_ball_lt_top.ne c)
  filter_upwards with u hu
  apply h
  apply mem_closedBall.mpr
  apply (dist_triangle (z+u) z v).trans
  rw [add_comm z u,dist_add_self_left]
  linarith [mem_ball_zero_iff.mp hu]


/-- Reduce the slope on the interior ball, extend and clip. The only possible
energy loss against the interior estimate is the normalized shell volume. -/
theorem cap_extend {ρ : ℝ} (hρ : 0 < ρ) (hB : ρ ≤ B) (hs : 2*δ ≤ s)
    (hf : LipschitzOnWith (1 + ρ.toNNReal) f (closedBall 0 (B-ρ))) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ z, g z ∈ Icc δ (s-δ)) ∧
      (∀ z ∈ closedBall (0:V) (B-ρ), g z = plateCap s δ ((1+ρ)⁻¹*f z)) ∧
      dirichlet B g ≤ dirichlet (B-ρ) f + (B^3-(B-ρ)^3) := by
  let u := fun z => (1+ρ)⁻¹ * f z
  have hu : LipschitzOnWith 1 u (closedBall 0 (B-ρ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz y hy
    have hi := hf.dist_le_mul z hz y hy
    simp only [NNReal.coe_add, NNReal.coe_one,Real.coe_toNNReal _ hρ.le,Real.dist_eq] at hi
    simp only [u,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (1+ρ)⁻¹),
      NNReal.coe_one,one_mul]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 1+ρ)).mpr hi
  obtain ⟨w,hw,hw'⟩ := hu.extend_real
  have hi : dirichlet (B-ρ) w = dirichlet (B-ρ) u := by
    unfold dirichlet
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    have he : u =ᶠ[𝓝 z] w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hw' (ball_subset_closedBall hy)
    dsimp
    rw [he.fderiv_eq]
  refine ⟨plateCap s δ ∘ w,by simpa using (cap_lip (δ := δ) (s := s)).comp hw,
    fun z => ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩,
    fun z hz => congrArg (plateCap s δ) (hw' hz).symm,?_⟩
  apply (range_contraction B hw cap_lip).trans
  apply (shell_energy hw (sub_nonneg.mpr hB) (sub_le_self _ hρ.le)).trans
  rw [hi]
  unfold u
  rw [dirichlet_scaled]
  have hl : (1+ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact add_le_add_left (mul_le_of_le_one_left (dirichlet_nonneg _ _)
    (by simpa using pow_le_pow_left₀ (by positivity) hl 2)) _


end Neumann
