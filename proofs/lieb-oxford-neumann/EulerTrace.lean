module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import EulerClip
public import WeakMinContinuous

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}
local notation "L²[" R "]" => Lp V 2 (volume.restrict (ball (0:V) R))

/-- The closed material region, excluding the two open plates. -/
def plateRegion (B r t δ : ℝ) (e : V) : Set V :=
  closedBall 0 B \ (ball (r • e) δ ∪ ball ((-t) • e) δ)

theorem plateRegion_compact (B r t δ : ℝ) (e : V) : IsCompact (plateRegion B r t δ e) :=
  (isCompact_closedBall (0:V) B).diff (isOpen_ball.union isOpen_ball)

private theorem constant_grad {x v : V} {c : ℝ} (h : ∀ z ∈ closedBall v δ, f z = c)
    (hx : x ∈ ball v δ) : gradient f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => c) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact h _ (ball_subset_closedBall hy)
  rw [gradient,he.fderiv_eq,(hasFDerivAt_const c x).fderiv,map_zero]

theorem plateEuler_flat {G : L²[B]} (h : plateEuler B s δ r t e n G) :
    ∀ᵐ x ∂volume.restrict (ball (0:V) B),
      x ∈ ball (r • e) δ ∪ ball ((-t) • e) δ → G x = 0 := by
  obtain ⟨u,hu,ht⟩ := h.1
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have ha (i : ℕ) : ⇑(plateGrad B (u i)) =ᵐ[volume.restrict (ball (0:V) B)] gradient (u i) := by
    obtain ⟨_,hi⟩ := (hu i).1
    exact plateGrad_ae B hi
  filter_upwards [hk,ae_all_iff.mpr ha] with x hx he
  intro hy
  refine tendsto_nhds_unique hx ?_
  refine (tendsto_const_nhds (x := (0:V))).congr fun i => ?_
  rw [he (k i)]
  symm
  rcases hy with hy|hy
  · exact constant_grad (hu _).2.1 hy
  · exact constant_grad (hu _).2.2 hy

theorem plateEuler_bound {G : L²[B]} (h : plateEuler B s δ r t e n G)
    {P : V → V} (hc : ContinuousOn P (plateRegion B r t δ e))
    (heq : ∀ᵐ x ∂volume.restrict (ball (0:V) B), x ∈ plateRegion B r t δ e → G x = P x) :
    ∃ C : ℝ≥0, ∀ᵐ x ∂volume.restrict (ball (0:V) B), ‖G x‖ ≤ C := by
  obtain ⟨M,hM⟩ := (plateRegion_compact B r t δ e).exists_bound_of_continuousOn hc
  refine ⟨⟨max 0 M,le_max_left ..⟩,?_⟩
  filter_upwards [plateEuler_flat h,heq,ae_restrict_mem measurableSet_ball] with x hx he hB
  change ‖G x‖ ≤ max 0 M
  by_cases hu : x ∈ ball (r • e) δ ∪ ball ((-t) • e) δ
  · rw [hx hu,norm_zero]
    exact le_max_left ..
  have hr : x ∈ plateRegion B r t δ e := ⟨ball_subset_closedBall hB,hu⟩
  rw [he hr]
  exact (hM x hr).trans (le_max_right ..)

theorem meridian_material {c : ℝ} (D : MeridianData B r t δ) (he : ‖e‖ = 1)
    (hc : c = r ∨ c = -t) {x : V} (hx : x ∈ D.annulus e c) :
    plateRegion B r t δ e ∩ ball (0:V) B ∈ 𝓝 x := by
  have hB := D.annulus_subset he hc hx
  obtain ⟨_,hd,_,_,hsep⟩ := D.radius_bounds (R := ‖x-c • e‖) hx
  have hs : dist (r • e) ((-t) • e) = r+t := by
    rw [dist_eq_norm,show r • e - (-t) • e = (r+t) • e by module,
      norm_smul,he,mul_one,Real.norm_of_nonneg (add_nonneg D.hr D.ht)]
  rw [← dist_eq_norm] at hd hsep
  have ht := dist_triangle (r • e) x ((-t) • e)
  rw [hs,dist_comm (r • e)] at ht
  have hp : δ < dist x (r • e) ∧ δ < dist x ((-t) • e) := by
    rcases hc with h|h <;> subst c <;> constructor <;> linarith
  filter_upwards [isOpen_ball.mem_nhds hB,
    (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hp.1),
    (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hp.2)]
      with y hy h₁ h₂
  exact ⟨⟨ball_subset_closedBall hy,fun h => h.elim (fun a => (not_lt_of_ge h₁.le) (mem_ball.mp a))
    (fun a => (not_lt_of_ge h₂.le) (mem_ball.mp a))⟩,hy⟩

end Neumann
