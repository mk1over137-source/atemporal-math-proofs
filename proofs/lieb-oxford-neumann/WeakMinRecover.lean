module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeakMinCompare

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

variable {ρ : ℝ} {x : V} {u : ℕ → V → ℝ}
  {G : Lp V 2 (volume.restrict (ball (0:V) B))}

/-!
## Bounded limiting fields have Lipschitz representatives

At each shrinking radius choose one approximant so close to the limit
that its ball average has a common Lipschitz bound on the corresponding
interior ball. Pass to a locally uniform limit of Lipschitz extensions,
anchored by the value on the upper plate. Comparison of the difference
energies identifies the gradient without requiring convergence of the
averages of an arbitrary vector field.
-/

private theorem fixed_value_compact (K : ℝ≥0) (p : V) (c : ℝ) :
    IsCompact {f : C(V,ℝ) | LipschitzWith K f ∧ f p = c} := by
  let S := {f : V → ℝ | LipschitzWith K f ∧ f p = c}
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have him : ContinuousMap.toFun '' {f : C(V,ℝ) | LipschitzWith K f ∧ f p = c} = S := by
      ext f
      exact ⟨by rintro ⟨g,hg,rfl⟩; exact hg,
        fun h => ⟨⟨f,h.1.continuous⟩,h,rfl⟩⟩
    rw [him]
    refine (isCompact_univ_pi fun x : V => isCompact_closedBall c ((K:ℝ)*dist x p)).of_isClosed_subset
      ?_ ?_
    · exact (isClosed_setOfPred_lipschitzWith K).inter
        (isClosed_eq (continuous_apply p) continuous_const)
    · intro f hf x _
      exact mem_closedBall.mpr (by simpa only [hf.2] using hf.1.dist_le_mul x p)
  · exact (LipschitzWith.uniformEquicontinuous _ K (fun f => f.property.1)).equicontinuous

private theorem fixed_value_limit {p : V} {c : ℝ} {w : ℕ → V → ℝ} {R : ℕ → ℝ}
    (hδ : 0 < δ) (hp : ‖p‖ + δ ≤ B)
    (hu : ∀ i z, z ∈ closedBall p δ → u i z = c)
    (hR : ∀ i, 0 < R i) (hl : Tendsto R atTop (𝓝 0))
    (hf : LipschitzWith K f) (ht : ∀ z, Tendsto (fun i => w i z) atTop (𝓝 (f z)))
    (he : ∀ i z, z ∈ closedBall (0:V) (B-R i) → w i z = ballSmooth (R i) (u i) z) :
    ∀ z ∈ closedBall p δ, f z = c := by
  have hi : EqOn f (fun _ => c) (ball p δ) := by
    intro z hz
    apply tendsto_nhds_unique_of_eventuallyEq (ht z) tendsto_const_nhds
    have hh : Tendsto (fun i => dist z p + R i) atTop (𝓝 (dist z p)) := by
      simpa using hl.const_add (dist z p)
    filter_upwards [hh.eventually (gt_mem_nhds (mem_ball.mp hz))] with i h
    have hm : z ∈ closedBall (0:V) (B-R i) := by
      apply mem_closedBall.mpr
      rw [← dist_zero_right] at hp
      linarith only [h,hp,dist_triangle z p 0]
    exact (he i z hm).trans (ballSmooth_plate (hR i) (hu i) z h.le)
  rw [← closure_ball p hδ.ne']
  exact fun _ hz => hi.closure hf.continuous continuous_const hz

/-- Only the limiting field needs an essential bound. No estimates on
the Lipschitz constants of the approximants are assumed. -/
theorem weakMin_representative (hδ : 0 < δ) (hr : ‖r • e‖ + δ ≤ B)
    (ht : ‖(-t) • e‖ + δ ≤ B) (hu : ∀ i, affinePlate s δ r t e (u i))
    (hG : Tendsto (fun i => plateGrad B (u i)) atTop (𝓝 G))
    (hb : ∀ᵐ x ∂volume.restrict (ball (0:V) B), ‖G x‖ ≤ K) :
    ∃ f, LipschitzWith (K+2) f ∧ affinePlate s δ r t e f ∧ plateGrad B f = G := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (step_tendsto.eventually (gt_mem_nhds hδ))
  let R (n : ℕ) := step (n+N)
  have hR (n : ℕ) : 0 < R n := step_pos _
  have hδ' (n : ℕ) : R n ≤ δ := (hN _ (Nat.le_add_left N n)).le
  have hB (n : ℕ) : R n ≤ B := by linarith only [hδ' n,hr,norm_nonneg (r • e)]
  have hl : Tendsto R atTop (𝓝 0) :=
    step_tendsto.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id)
  have hd : Tendsto (fun i => dist (plateGrad B (u i)) G ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hG).pow 2
  have happ (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ dist (plateGrad B (u i)) G ^ 2 ≤
      volume.real (ball (0:V) (R n)) := by
    have hM : 0 < volume.real (ball (0:V) (R n)) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0:V) (hR n)).ne' measure_ball_lt_top.ne
    obtain ⟨i,hi,he⟩ := ((eventually_ge_atTop n).and (hd.eventually (gt_mem_nhds hM))).exists
    exact ⟨i,hi,he.le⟩
  choose j hj hc using happ
  have hj' : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  choose w hw he using fun n =>
    (weakMin_smooth_lip (hu (j n)).1.choose_spec (hR n) hb (hc n)).extend_real
  have ha (n : ℕ) : w n (r • e) = s-δ := by
    have hm : r • e ∈ closedBall (0:V) (B-R n) :=
      mem_closedBall_zero_iff.mpr (by linarith only [hδ' n,hr])
    exact ((he n) hm).symm.trans (ballSmooth_plate (hR n) (hu (j n)).2.1 _
      (by simpa using hδ' n))
  let F : ℕ → C(V,ℝ) := fun n => ⟨w n,(hw n).continuous⟩
  obtain ⟨f,⟨hf,_⟩,φ,hφ,hlim⟩ :=
    (fixed_value_compact (K+2) (r • e) (s-δ)).tendsto_subseq (x := F)
      (fun n => ⟨hw n,ha n⟩)
  have hz (z : V) : Tendsto (fun i => w (φ i) z) atTop (𝓝 (f z)) :=
    hlim.eval (tendsto_const_nhds (x := z))
  have he' (i : ℕ) (z : V) (hm : z ∈ closedBall (0:V) (B-R (φ i))) :
      w (φ i) z = ballSmooth (R (φ i)) (u (j (φ i))) z := ((he (φ i)) hm).symm
  have hq : Tendsto (fun i => R (φ i)) atTop (𝓝 0) := hl.comp hφ.tendsto_atTop
  refine ⟨f,hf,⟨⟨_,hf⟩,?_,?_⟩,?_⟩
  · exact fixed_value_limit hδ hr (fun i => (hu (j (φ i))).2.1)
      (fun i => hR (φ i)) hq hf hz he'
  · exact fixed_value_limit hδ ht (fun i => (hu (j (φ i))).2.2)
      (fun i => hR (φ i)) hq hf hz he'
  · exact weakMin_identify (fun i => (hu (j (φ i))).1)
      (hG.comp (hj'.comp hφ.tendsto_atTop))
      (fun i => ⟨hR (φ i),hB (φ i)⟩) hq (fun i => hw (φ i)) hf hz he'

end Neumann
