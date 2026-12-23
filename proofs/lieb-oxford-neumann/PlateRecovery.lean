module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateApprox
public import SmoothGradient
public import SmoothEnergy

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

private theorem smooth_value {c ρ : ℝ} (hρ : 0 < ρ) (hB : b + δ ≤ B) (hv : ‖v‖ ≤ b)
    (hw : dist v w ≤ ρ) (hf : ∀ z ∈ closedBall w δ, f z = c)
    (hg : ∀ z ∈ closedBall (0:V) (B-ρ), g z = plateCap s δ ((1+ρ)⁻¹*ballSmooth ρ f z))
    (z : V) (hz : dist z v + 2*ρ ≤ δ) : g z = plateCap s δ ((1+ρ)⁻¹*c) := by
  have hi : z ∈ closedBall (0:V) (B-ρ) := by
    apply mem_closedBall.mpr
    rw [← dist_zero_right] at hv
    linarith [dist_triangle z v 0]
  rw [hg z hi,ballSmooth_plate hρ hf z (by linarith [dist_triangle z v w])]

/-- A single smoothing scale. Moving centers shrink the regions
of exact prescribed values by a further radius. -/
theorem plateSet_approx (hB : b+δ ≤ B) (hs : 2*δ ≤ s) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (he : ‖e‖ = 1) (hx : x ∈ plateSet P b B s δ r t e) (hz : x.2.2 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρB : ρ ≤ B) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ z, g z ∈ Icc δ (s-δ)) ∧
      (∀ z, dist z (x.1.1 • e) + 2*ρ ≤ δ → g z = plateCap s δ ((1+ρ)⁻¹*(s-δ))) ∧
      (∀ z, dist z ((-x.1.2) • e) + 2*ρ ≤ δ → g z = plateCap s δ ((1+ρ)⁻¹*δ)) ∧
      dirichlet B g ≤ x.2.1 + ρ + (B^3-(B-ρ)^3) := by
  obtain ⟨η,hη,hk⟩ := ballSmooth_lip P hρ hρ B
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure (plateTrials P b B s δ r t e) from hx) _ (lt_min hρ hη)
  simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq] at hxy
  simp only [lt_min_iff,abs_lt] at hxy
  obtain ⟨_,L,u,hu,_,hp,hm,huE,huH⟩ := hy
  have hl := hk L u hu (huH.trans (by linarith only [hz,hxy.2.2.2.1]))
  obtain ⟨a,ha,ha',hi,haE⟩ := cap_extend hρ hρB hs hl
  have hb := (plateSet_box hx).1
  have h₁ : ‖x.1.1 • e‖ ≤ b := by
    rw [norm_smul,he,mul_one,Real.norm_of_nonneg (hr.trans hb.1.1)]
    exact hb.1.2
  have h₂ : ‖(-x.1.2) • e‖ ≤ b := by
    rw [norm_smul,he,mul_one,norm_neg,Real.norm_of_nonneg (ht.trans hb.2.1)]
    exact hb.2.2
  refine ⟨a,ha,ha',smooth_value hρ hB h₁ ?_ hp hi,smooth_value hρ hB h₂ ?_ hm hi,
    haE.trans (add_le_add_left ((ballSmooth_energy hu hρ B
      (ballSmooth_gradient hu hρ)).trans (huE.trans ?_)) _)⟩
  · rw [dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
    exact (abs_lt.mpr hxy.1.1.1).le
  · rw [neg_smul,neg_smul,dist_neg_neg,dist_eq_norm,← sub_smul,norm_smul,he,mul_one,
      Real.norm_eq_abs]
    exact (abs_lt.mpr hxy.1.2.1).le
  · linarith only [hxy.2.1.1.1]

private theorem plate_compact (s δ : ℝ) :
    IsCompact {f : C(V,ℝ) | LipschitzWith 1 f ∧ ∀ x, f x ∈ Icc δ (s-δ)} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have him : ContinuousMap.toFun '' {f : C(V,ℝ) | LipschitzWith 1 f ∧ ∀ x, f x ∈ Icc δ (s-δ)} =
        {f : V → ℝ | LipschitzWith 1 f} ∩ {f : V → ℝ | ∀ x, f x ∈ Icc δ (s-δ)} := by
      ext f
      exact ⟨by rintro ⟨g,hg,rfl⟩; exact hg,
        fun h => ⟨⟨f,h.1.continuous⟩,h,rfl⟩⟩
    rw [him]
    exact (isCompact_pi_infinite (s := fun _ : V => Icc δ (s-δ)) (fun _ => isCompact_Icc)).inter_left
      (isClosed_setOfPred_lipschitzWith 1)
  · exact (LipschitzWith.uniformEquicontinuous _ 1 (fun f => f.property.1)).equicontinuous


/-- Recovery on the entire closed plate, by eventual exact values in
the interior and continuity up to its boundary. -/
private theorem recover_plate {c : ℝ} {a : ℕ → V → ℝ} {k : ℕ → ℕ}
    (hδ : 0 < δ) (hc : c ∈ Icc δ (s-δ)) (hf : Continuous f)
    (ha : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (f z)))
    (hk : Tendsto k atTop atTop)
    (hp : ∀ n z, dist z v + 2*step (k n) ≤ δ →
      a n z = plateCap s δ ((1+step (k n))⁻¹*c)) :
    ∀ z ∈ closedBall v δ, f z = c := by
  have hi : EqOn f (fun _ => c) (ball v δ) := by
    intro z hz
    have hl : Tendsto (fun n => dist z v + 2*step (k n)) atTop (𝓝 (dist z v)) := by
      simpa using (((step_tendsto.comp hk).const_mul 2).const_add (dist z v))
    apply tendsto_nhds_unique_of_eventuallyEq (ha z) ((cap_tendsto hc).comp hk)
    filter_upwards [hl.eventually (gt_mem_nhds (mem_ball.mp hz))] with n hn
    exact hp n z hn.le
  rw [← closure_ball v hδ.ne']
  exact fun _ hz => hi.closure hf continuous_const hz

/-- The zero face of the finite-dimensional closure has exact recovery,
even though no common slope bound is imposed on the defining trials. -/
theorem plateSet_recover (hB : b+δ ≤ B) (hδ : 0 < δ) (hs : 2*δ ≤ s) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (he : ‖e‖ = 1) (hx : x ∈ plateSet P b B s δ r t e) (hz : x.2.2 = 0) :
    ∃ g, polePlates s δ (x.1.1 • e) ((-x.1.2) • e) g ∧ dirichlet B g ≤ x.2.1 := by
  have hB' : 0 < B := by
    have hi := (plateSet_box hx).1.1
    linarith [hi.1,hi.2]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (step_tendsto.eventually (gt_mem_nhds hB'))
  choose g hg hm hp hq hE using fun n : ℕ =>
    plateSet_approx hB hs hr ht he hx hz (step_pos (n+N)) (hN _ (Nat.le_add_left N n)).le
  let F : ℕ → C(V,ℝ) := fun n => ⟨g n,(hg n).continuous⟩
  obtain ⟨f,⟨hf,hf'⟩,φ,hφ,hlim⟩ :=
    (plate_compact s δ).tendsto_subseq (x := F) (fun n => ⟨hg n,hm n⟩)
  have ha (z : V) : Tendsto (fun n => g (φ n) z) atTop (𝓝 (f z)) :=
    hlim.eval (tendsto_const_nhds (x := z))
  have hk : Tendsto (fun n => φ n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) N) hφ.tendsto_atTop
  have hi : δ ≤ s-δ := by linarith
  refine ⟨f,⟨hf,hf',recover_plate hδ ⟨hi,le_rfl⟩ hf.continuous ha hk (fun n => hp (φ n)),
    recover_plate hδ ⟨le_rfl,hi⟩ hf.continuous ha hk (fun n => hq (φ n))⟩,?_⟩
  have hl := step_tendsto.comp hk
  have hc : Tendsto (fun n => x.2.1 + step (φ n+N) + (B^3-(B-step (φ n+N))^3))
      atTop (𝓝 x.2.1) := by
    have hj := (hl.const_add x.2.1).add (((hl.const_sub B).pow 3).const_sub (B^3))
    rw [show x.2.1+0+(B^3-(B-0)^3) = x.2.1 by ring] at hj
    exact hj
  apply le_of_tendsto (meshEnergy_tendsto (B := B) hf.lipschitzOnWith)
  refine Eventually.of_forall fun k => ?_
  exact le_of_tendsto_of_tendsto' (meshEnergy_pointwise (B := B) (fun n => hg (φ n)) hf ha k)
    hc fun n => (meshEnergy_le (hg (φ n)).lipschitzOnWith k).trans (hE (φ n))

end Neumann
