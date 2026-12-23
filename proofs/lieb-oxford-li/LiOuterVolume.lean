module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiOuterPoly

@[expose] public section

/-!
Use contracted copies of finite polytopes to bound the volume of a measurable cell containing
the strict weighted winners.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space


/-- The finite polytopes are scaled strictly inwards before taking volumes.
A limit of real numbers suffices, without any tie sets or nestedness. -/
theorem outer_volume {ι : Type} [Finite ι] (F : Obstacles ι) (hv : PolyVolume)
    {D : Set R3} (hD : MeasurableSet D) (hD' : D ⊆ closedBall 0 outerR)
    (hsub : ∀ y, ‖y‖ ≤ outerR → (∀ i, ‖y‖ < ‖y - F.p i‖ / F.r i) → y ∈ D) :
    1/0.78 ≤ raw.space.real D := by
  have hl (l : ℝ) (hp : 0 < l) (hu : l < 1) :
      l^3 * (1/0.78) ≤ raw.space.real D := by
    obtain ⟨P,hP,hp'⟩ := outer_poly F hv hp hu
    let E := (fun y : R3 => (0:R3) + l • y) ⁻¹' D
    have hs : P ⊆ E := by
      intro y hy
      obtain ⟨h1,h2⟩ := hp' y hy
      change (0:R3) + l • y ∈ D
      rw [zero_add]
      exact hsub _ h1 h2
    have hb : E ⊆ closedBall (0:R3) (outerR/l) := by
      intro y hy
      have h0 := hD' hy
      dsimp only at h0
      rw [zero_add,mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hp.le] at h0
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hp,mul_comm]
      exact h0
    have hf : raw.space E ≠ ∞ := by
      rw [Y.raw_space_eq,smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hb).trans_lt
        (measure_closedBall_lt_top (μ:=volume))).ne
    have hi := hP.trans (measureReal_mono hs hf)
    rw [volume_scale (0:R3) hp D hD] at hi
    exact (le_inv_mul_iff₀ (pow_pos hp 3)).mp hi
  have hc : Continuous (fun l : ℝ => l^3 * (1/0.78)) := by fun_prop
  have ht : Tendsto (fun l : ℝ => l^3 * (1/0.78)) (𝓝[<] (1:ℝ)) (𝓝 (1/0.78)) := by
    simpa only [one_pow,one_mul] using
      ((hc.continuousAt (x:=1)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ)))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with l hu hp
  exact hl l hp hu

end YongLi
