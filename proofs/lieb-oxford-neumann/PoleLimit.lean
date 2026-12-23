module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FiniteRate

@[expose] public section

open Filter Set
open scoped Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem pole_compact (s : ℝ) :
    IsCompact {f : C(V,ℝ) | LipschitzWith 1 f ∧ ∀ x, f x ∈ Icc 0 s} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have him : ContinuousMap.toFun '' {f : C(V,ℝ) | LipschitzWith 1 f ∧ ∀ x, f x ∈ Icc 0 s} =
        {f : V → ℝ | LipschitzWith 1 f} ∩ {f : V → ℝ | ∀ x, f x ∈ Icc 0 s} := by
      ext f
      exact ⟨by rintro ⟨g,hg,rfl⟩; exact hg,
        fun h => ⟨⟨f,h.1.continuous⟩,h,rfl⟩⟩
    rw [him]
    exact (isCompact_pi_infinite (s := fun _ : V => Icc 0 s) (fun _ => isCompact_Icc)).inter_left
      (isClosed_setOfPred_lipschitzWith 1)
  · exact (LipschitzWith.uniformEquicontinuous _ 1 (fun f => f.property.1)).equicontinuous

/-- Vanishing errors at two fixed poles and in the energy bound suffice.
Pass to the limit at each fixed mesh scale before taking the Dirichlet limit. -/
theorem pole_limit {B s A : ℝ} {v w : V}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : V → ℝ, LipschitzWith 1 g ∧
      (∀ x, g x ∈ Icc 0 s) ∧ |g v - s| ≤ ε ∧ |g w| ≤ ε ∧ dirichlet B g ≤ A + ε) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g v = s ∧ g w = 0 ∧ dirichlet B g ≤ A := by
  choose g hg hr hv hw he using fun n => h (step n) (step_pos n)
  let F : ℕ → C(V,ℝ) := fun n => ⟨g n, (hg n).continuous⟩
  obtain ⟨f,⟨hf,hfr⟩,φ,hφ,ht⟩ :=
    (pole_compact s).tendsto_subseq (x := F) (fun n => ⟨hg n,hr n⟩)
  have hx (x : V) : Tendsto (fun n => g (φ n) x) atTop (𝓝 (f x)) :=
    ht.eval (tendsto_const_nhds (x := x))
  have hε : Tendsto (fun n => step (φ n)) atTop (𝓝 0) := step_tendsto.comp hφ.tendsto_atTop
  refine ⟨f,hf,hfr,?_,?_,?_⟩
  · have hi := le_of_tendsto_of_tendsto' ((hx v).sub_const s).abs hε (fun n => hv (φ n))
    simpa [sub_eq_zero] using hi
  · simpa using le_of_tendsto_of_tendsto' (hx w).abs hε (fun n => hw (φ n))
  · apply le_of_tendsto (meshEnergy_tendsto (B := B) hf.lipschitzOnWith)
    refine Eventually.of_forall fun k => ?_
    have hcost := meshEnergy_pointwise (B := B) (fun n => hg (φ n)) hf hx k
    have hb : Tendsto (fun n => A + step (φ n)) atTop (𝓝 A) := by simpa using hε.const_add A
    exact le_of_tendsto_of_tendsto' hcost hb fun n =>
      (meshEnergy_le (hg (φ n)).lipschitzOnWith k).trans (he (φ n))

end Neumann
