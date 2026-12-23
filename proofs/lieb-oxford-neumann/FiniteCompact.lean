module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import FiniteEnergy

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

theorem energySet_nonempty (B : ℝ) (hs : 0 < s) (hsb : s ≤ 2*b) :
    (energySet b B s).Nonempty := by
  let u := (s/2) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hu : ‖u‖ = s/2 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s/2),
      OrthonormalBasis.norm_eq_one, mul_one]
  refine ⟨_, fun x => dist x (-u) - dist 0 (-u), u, -u, ?_, sub_self _,
    by linarith, by rw [norm_neg]; linarith, ?_, rfl⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right, Real.dist_eq, NNReal.coe_one, one_mul] using
      (abs_dist_sub_le x y (-u))
  · simp only [dist_self, sub_sub_sub_cancel_right, sub_zero]
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hu]
    norm_num
    ring

theorem exact_energy_pos (hb : 0 < b) (hbB : b < B) (hs : 0 < s)
    {e : ℝ} (he : e ∈ energySet b B s) : 0 < e := by
  obtain ⟨f,u,v,hf,_,hu,hv,hgap,rfl⟩ := he
  let d := min s (2*(B-b))
  have hd : 0 < d := lt_min hs (by linarith)
  have hl : d < 4*(B-b) := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨x,hx,hxe⟩ := (convex_closedBall (0:V) b).isPreconnected.intermediate_value
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
    (f := f) hf.continuous.continuousOn
    (show f v + d ∈ Icc (f v) (f u) from ⟨by linarith, by linarith [show d ≤ s from min_le_left _ _]⟩)
  exact (gap_energy_bound hb hbB hd hl (mem_closedBall_zero_iff.mp hx) hv (f := f)
    (fun x y _ _ => by simpa [Real.dist_eq] using hf.dist_le_mul x y) (by linarith)).1

theorem gapRatio_energy {r : ℝ} (hbB : b < B) (hr : r ∈ gapRatios b B s) :
    ∃ e ∈ energySet b B s, r = s^3/e := by
  obtain ⟨f,u,v,hu,hv,hf,he,rfl⟩ := hr
  have h : LipschitzOnWith 1 f (closedBall 0 B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [Real.dist_eq] using hf x y (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)
  obtain ⟨g,hg,hfg⟩ := h.extend_real
  refine ⟨dirichlet B f, ⟨fun x => g x - g 0,u,v,?_,sub_self _,hu,hv,?_,?_⟩,rfl⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right] using hg.dist_le_mul x y
  · rw [sub_sub_sub_cancel_right, ← hfg (mem_closedBall_zero_iff.mpr (hu.trans hbB.le)),
      ← hfg (mem_closedBall_zero_iff.mpr (hv.trans hbB.le)), he]
  · unfold dirichlet
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hg' : f =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hfg (ball_subset_closedBall hy)
    dsimp
    rw [hg'.fderiv_eq, fderiv_sub_const]

private theorem anchored_compact :
    IsCompact {f : C(V,ℝ) | LipschitzWith 1 f ∧ f 0 = 0} := by
  let S := {f : V → ℝ | LipschitzWith 1 f ∧ f 0 = 0}
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have him : ContinuousMap.toFun '' {f : C(V,ℝ) | LipschitzWith 1 f ∧ f 0 = 0} = S := by
      ext f
      exact ⟨by rintro ⟨g,hg,rfl⟩; exact hg,
        fun h => ⟨⟨f,h.1.continuous⟩,h,rfl⟩⟩
    rw [him]
    refine (isCompact_univ_pi fun x : V => isCompact_closedBall (0:ℝ) ‖x‖).of_isClosed_subset ?_ ?_
    · have hi : S = (⋂ x : V, ⋂ y : V, {f : V → ℝ | dist (f x) (f y) ≤ dist x y}) ∩
          {f : V → ℝ | f 0 = 0} := by
        ext f
        simp [S,lipschitzWith_iff_dist_le_mul]
      rw [hi]
      exact (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const).inter
          (isClosed_eq (continuous_apply _) continuous_const)
    · intro f hf x _
      exact mem_closedBall.mpr (by simpa [hf.2] using hf.1.dist_le_mul x 0)
  · exact (LipschitzWith.uniformEquicontinuous _ 1 (fun f => f.property.1)).equicontinuous

/-- Compactness for moving points, moving scales and approximate gaps.
The energy assumption is imposed only at the current scale, so this also
gives the lower semicontinuity needed for the finite optimization. -/
theorem limit_energy {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop)
    {g : ℕ → V → ℝ} {u v : ℕ → V} {A C : ℝ}
    (hg : ∀ n, LipschitzWith 1 (g n)) (hz : ∀ n, g n 0 = 0)
    (hu : ∀ n, ‖u n‖ ≤ b) (hv : ∀ n, ‖v n‖ ≤ b)
    (hd : ∀ n, |g n (u n) - g n (v n) - s| ≤ 2*(step (ι n))^2)
    (he : ∀ n, meshEnergy B (ι n) (g n) ≤ A + C*step (ι n)) :
    ∃ e ∈ energySet b B s, e ≤ A := by
  let F : ℕ → C(V,ℝ) := fun n => ⟨g n,(hg n).continuous⟩
  let K := isCompact_closedBall (0:V) b
  obtain ⟨⟨f,a,c⟩,⟨⟨hf,hz'⟩,ha,hc⟩,φ,hφ,ht⟩ :=
    (anchored_compact.prod (K.prod K)).tendsto_subseq
      (x := fun n => (F n,u n,v n))
      (fun n => ⟨⟨hg n,hz n⟩,mem_closedBall_zero_iff.mpr (hu n),mem_closedBall_zero_iff.mpr (hv n)⟩)
  have hφ' := hι.comp hφ.tendsto_atTop
  have hh : Tendsto (fun n => step (ι (φ n))) atTop (𝓝 0) := step_tendsto.comp hφ'
  have ht' : Tendsto (fun n => F (φ n)) atTop (𝓝 f) := ht.fst_nhds
  refine ⟨_, ⟨f,a,c,hf,hz',mem_closedBall_zero_iff.mp ha,mem_closedBall_zero_iff.mp hc,?_,rfl⟩,?_⟩
  · have hval : Tendsto (fun n => |g (φ n) (u (φ n)) - g (φ n) (v (φ n)) - s|) atTop
        (𝓝 |f a - f c - s|) :=
      (((ht'.eval ht.snd_nhds.fst_nhds).sub (ht'.eval ht.snd_nhds.snd_nhds)).sub_const s).abs
    have hi := le_of_tendsto_of_tendsto' hval ((hh.pow 2).const_mul 2) (fun n => hd (φ n))
    simpa [sub_eq_zero] using hi
  · apply le_of_tendsto (meshEnergy_tendsto (B := B) hf.lipschitzOnWith)
    refine Eventually.of_forall fun k => ?_
    have hcost := meshEnergy_pointwise (B := B) (fun n => hg (φ n)) hf
      (fun x => ht'.eval (tendsto_const_nhds (x := x))) k
    have hbound : Tendsto (fun n => A + C * step (ι (φ n))) atTop (𝓝 A) := by
      simpa using (hh.const_mul C).const_add A
    apply le_of_tendsto_of_tendsto hcost hbound
    filter_upwards [hφ'.eventually (eventually_ge_atTop k)] with n hn
    exact (meshEnergy_mono (B := B) (hg (φ n)).lipschitzOnWith hn).trans (he (φ n))

end Neumann
