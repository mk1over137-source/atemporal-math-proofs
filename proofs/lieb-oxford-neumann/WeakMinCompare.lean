module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeakMinBound

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

variable {ρ : ℝ} {x : V} {u : ℕ → V → ℝ}
  {G : Lp V 2 (volume.restrict (ball (0:V) B))}

variable {w : ℕ → V → ℝ} {R : ℕ → ℝ}

private theorem smooth_energy_sub (hg : LipschitzWith L g)
    {a : V → ℝ} (ha : ∃ M, LipschitzWith M a) (hρ : 0 < ρ)
    (he : ∀ z ∈ closedBall (0:V) (B-ρ), f z = ballSmooth ρ a z) :
    dirichlet (B-ρ) (f - ballSmooth ρ g) ≤ dirichlet B (a-g) := by
  obtain ⟨M,hM⟩ := ha
  have hs : LipschitzWith (M+L) (a-g) := hM.sub hg
  refine le_trans (le_of_eq ?_) (ballSmooth_energy hs hρ B (ballSmooth_gradient hs hρ))
  unfold dirichlet
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  have ht : f - ballSmooth ρ g =ᶠ[𝓝 z] ballSmooth ρ (a-g) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    rw [Pi.sub_apply,he y (ball_subset_closedBall hy),ballSmooth_sub hM hg]
  dsimp only
  rw [ht.fderiv_eq]

/-- Compare against any fixed Lipschitz test after averaging both
functions on the same shrinking balls. -/
theorem weakMin_dist (hu : ∀ i, ∃ L, LipschitzWith L (u i))
    (hG : Tendsto (fun i => plateGrad B (u i)) atTop (𝓝 G))
    (hR : ∀ i, 0 < R i ∧ R i ≤ B) (hl : Tendsto R atTop (𝓝 0))
    (hw : ∀ i, LipschitzWith K (w i)) (hf : LipschitzWith K f)
    (ht : ∀ x, Tendsto (fun i => w i x) atTop (𝓝 (f x)))
    (he : ∀ i z, z ∈ closedBall (0:V) (B-R i) → w i z = ballSmooth (R i) (u i) z)
    (hg : LipschitzWith L g) : dist (plateGrad B f) (plateGrad B g) ≤ dist G (plateGrad B g) := by
  have hlim : Tendsto (fun i => dirichlet B (u i - g)) atTop
      (𝓝 (3/(4*Real.pi) * dist G (plateGrad B g)^2)) := by
    have hd : Tendsto (fun i => dist (plateGrad B (u i)) (plateGrad B g)) atTop
        (𝓝 (dist G (plateGrad B g))) := hG.dist tendsto_const_nhds
    refine ((hd.pow 2).const_mul _).congr' (Eventually.of_forall fun i => ?_)
    exact (weakMin_dirichlet_dist B (hu i).choose_spec hg).symm
  have hsub : Tendsto (fun i => B-R i) atTop (𝓝 B) := by simpa using hl.const_sub B
  have hp : dirichlet B (f-g) ≤ 3/(4*Real.pi) * dist G (plateGrad B g)^2 := by
    refine weakMin_lower (u := fun i => w i - ballSmooth (R i) g)
      (fun i => (hw i).sub (ballSmooth_fixed_lip hg (hR i).1)) (hf.sub hg)
      (fun x => (ht x).sub (ballSmooth_point hg x (fun i => (hR i).1) hl))
      (fun i => ⟨sub_nonneg.mpr (hR i).2,sub_le_self _ (hR i).1.le⟩) hsub ?_ hlim
    exact fun i => smooth_energy_sub hg (hu i) (hR i).1 (he i)
  rw [weakMin_dirichlet_dist B hf hg] at hp
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) dist_nonneg
    (le_of_mul_le_mul_left hp (by positivity))

theorem weakMin_identify (hu : ∀ i, ∃ L, LipschitzWith L (u i))
    (hG : Tendsto (fun i => plateGrad B (u i)) atTop (𝓝 G))
    (hR : ∀ i, 0 < R i ∧ R i ≤ B) (hl : Tendsto R atTop (𝓝 0))
    (hw : ∀ i, LipschitzWith K (w i)) (hf : LipschitzWith K f)
    (ht : ∀ x, Tendsto (fun i => w i x) atTop (𝓝 (f x)))
    (he : ∀ i z, z ∈ closedBall (0:V) (B-R i) → w i z = ballSmooth (R i) (u i) z) :
    plateGrad B f = G := by
  have hd (P : Lp V 2 (volume.restrict (ball (0:V) B))) :
      Tendsto (fun i => dist P (plateGrad B (u i))) atTop (𝓝 (dist P G)) :=
    tendsto_const_nhds.dist hG
  have h := le_of_tendsto_of_tendsto' (hd (plateGrad B f)) (hd G)
    (fun i => weakMin_dist hu hG hR hl hw hf ht he (hu i).choose_spec)
  rw [dist_self] at h
  exact dist_le_zero.mp h

end Neumann
