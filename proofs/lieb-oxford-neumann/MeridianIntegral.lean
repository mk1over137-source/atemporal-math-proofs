module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianPull

@[expose] public section

/-!
# Differentiating the pullback integral

A positive Jacobian window uniform in the angle gives a compact
dominating set. The parameter derivative is continuous there, so its
norm has a constant integrable majorant on the shell rectangle.
-/

open Metric Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ
variable {B r t δ R c z a b σ τ : ℝ} {x : H}
namespace MeridianData
variable (D : MeridianData B r t δ)
variable {κ : ℝ}

theorem jacobian_window (κ : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ Icc (-a) a ×ˢ D.band, 0 < axialJac κ y.1 y.2.2 := by
  let a := 1 / (2*(|κ|+1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  intro y hy
  have h₁ := abs_le.mpr hy.1
  have h₂ := abs_le.mpr hy.2.2
  have h : |y.1*(κ*y.2.2)| < 1 := by
    calc
      _ = |y.1| * (|κ| * |y.2.2|) := by rw [abs_mul,abs_mul]
      _ ≤ a * ((|κ|+1) * 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = 1/2 := by unfold a; field_simp
      _ < 1 := by norm_num
  unfold axialJac
  linarith only [(abs_lt.mp h).1]

theorem rate_continuous (L : D.Mechanics) (hc : c = r ∨ c = -t) (κ : ℝ) :
    ContinuousOn (D.densityRate L c κ 0) D.band := by
  obtain ⟨a,ha,hj⟩ := D.jacobian_window κ
  have h := (D.density_continuous L hc (I := Icc (-a) a) (κ := κ)
    (fun y hy => (hj y hy).ne')).2
  exact h.comp' (continuous_const.prodMk continuous_id').continuousOn
    (fun _ hp => ⟨⟨neg_nonpos.mpr ha.le,ha.le⟩,hp⟩)

private theorem differentiate_box {S : Set H} {I : Set ℝ}
    {f g : ℝ → H → ℝ} (hs : IsCompact S) (hi : IsCompact I) (hn : I ∈ 𝓝 0)
    (hf : ContinuousOn (fun y : ℝ × H => f y.1 y.2) (I ×ˢ S))
    (hg : ContinuousOn (fun y : ℝ × H => g y.1 y.2) (I ×ˢ S))
    (hd : ∀ p ∈ S, ∀ τ ∈ I, HasDerivAt (fun z => f z p) (g τ p) τ) :
    HasDerivAt (fun τ => ∫ p in S, f τ p) (∫ p in S, g 0 p) 0 := by
  obtain ⟨M,hM⟩ := (hi.prod hs).exists_bound_of_continuousOn hg
  have hF (τ : ℝ) (hτ : τ ∈ I) : ContinuousOn (f τ) S :=
    hf.comp' (continuous_const.prodMk continuous_id').continuousOn (fun _ hp => ⟨hτ,hp⟩)
  have hG : ContinuousOn (g 0) S :=
    hg.comp' (continuous_const.prodMk continuous_id').continuousOn
      (fun _ hp => ⟨mem_of_mem_nhds hn,hp⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
    (F := f) (F' := g) (bound := fun _ => M) hn ?_
    ((hF _ (mem_of_mem_nhds hn)).integrableOn_compact hs)
    (hG.aestronglyMeasurable hs.measurableSet) ?_
    (continuousOn_const.integrableOn_compact hs) ?_).2
  · filter_upwards [hn] with τ hτ using (hF τ hτ).aestronglyMeasurable hs.measurableSet
  · filter_upwards [ae_restrict_mem hs.measurableSet] with p hp τ hτ using hM (τ,p) ⟨hτ,hp⟩
  · filter_upwards [ae_restrict_mem hs.measurableSet] with p hp using hd p hp

theorem integrate_rate (L : D.Mechanics) (hc : c = r ∨ c = -t) (κ : ℝ) :
    HasDerivAt (fun τ => ∫ p in D.band, D.workDensity L c κ τ p)
      (∫ p in D.band, D.densityRate L c κ 0 p) 0 := by
  obtain ⟨a,ha,hj⟩ := D.jacobian_window κ
  obtain ⟨hf,hg⟩ := D.density_continuous L hc (I := Icc (-a) a) (κ := κ)
    (fun y hy => (hj y hy).ne')
  exact differentiate_box D.band_compact isCompact_Icc
    (Icc_mem_nhds (neg_lt_zero.mpr ha) ha) hf hg
    (fun p hp τ hτ => D.density_deriv L c (hj (τ,p) ⟨hτ,hp⟩).ne')

end MeridianData
end Neumann
