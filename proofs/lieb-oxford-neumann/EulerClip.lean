module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import EulerLimit
public import WeakMinRecover
public import StaticPlate

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}
local notation "L²[" R "]" => Lp V 2 (volume.restrict (ball (0:V) R))

private theorem cap_lipschitz (s δ : ℝ) : LipschitzWith 1 (plateCap s δ) := by
  have hc (z : ℝ) : LipschitzWith 1 (fun _ : ℝ => z) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [dist_nonneg]
  change LipschitzWith 1 (fun a : ℝ => max δ (min (s-δ) a))
  simpa only [id_eq,max_self] using (hc δ).max ((hc (s-δ)).min LipschitzWith.id)

private theorem cap_density (n : ℕ) (hs : 2*δ ≤ s) (hf : LipschitzWith K f) (x : V) :
    plateDensity n (plateCap s δ ∘ f) x ≤ plateDensity n f x := by
  let g := plateCap s δ ∘ f
  have he : δ ≤ s-δ := by linarith
  have h : fderiv ℝ g x = 0 ∨ fderiv ℝ g x = fderiv ℝ f x := by
    rcases le_or_gt (f x) δ with h|h
    · left
      have hm : IsMinOn g univ x := by
        apply isMinOn_univ_iff.mpr
        intro y
        change max δ (min (s-δ) (f x)) ≤ max δ (min (s-δ) (f y))
        rw [max_eq_left ((min_le_right ..).trans h)]
        exact le_max_left ..
      exact (hm.isLocalMin univ_mem).fderiv_eq_zero
    rcases le_or_gt (s-δ) (f x) with hl|hl
    · left
      have hm : IsMaxOn g univ x := by
        apply isMaxOn_univ_iff.mpr
        intro y
        change max δ (min (s-δ) (f y)) ≤ max δ (min (s-δ) (f x))
        rw [min_eq_left hl,max_eq_right he]
        exact max_le he (min_le_left ..)
      exact (hm.isLocalMax univ_mem).fderiv_eq_zero
    right
    have heq : g =ᶠ[𝓝 x] f := by
      filter_upwards [hf.continuous.continuousAt.eventually (Ioo_mem_nhds h hl)] with y hy
      exact (congrArg (max δ) (min_eq_right hy.2.le)).trans (max_eq_right hy.1.le)
    exact heq.fderiv_eq
  change plateLaw n ‖fderiv ℝ g x‖ ≤ plateLaw n ‖fderiv ℝ f x‖
  rcases h with h|h
  · rw [h,norm_zero,show plateLaw n 0 = 0 by simp [plateLaw,plateH_zero zero_le_one]]
    exact plateLaw_nonneg n (norm_nonneg _)
  rw [h]

/-- Once the weak gradient has an essential bound the full clipped
function, including the weak identity for all tests, is recoverable. -/
theorem plateEuler_recover {G : L²[B]} (h : plateEuler B s δ r t e n G)
    (hδ : 0 < δ) (hs : 2*δ ≤ s) (hr : ‖r • e‖ + δ ≤ B) (ht : ‖(-t) • e‖ + δ ≤ B)
    (hb : ∀ᵐ x ∂volume.restrict (ball (0:V) B), ‖G x‖ ≤ K) :
    ∃ u, LipschitzWith (K+2) u ∧ plateTest s δ r t e u ∧ plateGrad B u = G ∧
      ∀ (J : ℝ≥0) (v : V → ℝ), LipschitzWith J v → plateTest s δ r t e v →
        (∫ x in ball (0:V) B, platePair n u v x) = 0 := by
  obtain ⟨a,ha,hlim⟩ := h.1
  obtain ⟨u,hu,hf,hG⟩ := weakMin_representative hδ hr ht ha hlim hb
  let v := plateCap s δ ∘ u
  have hv : LipschitzWith (K+2) v := by simpa using (cap_lipschitz s δ).comp hu
  have he : δ ≤ s-δ := by linarith
  have hp : plateTest s δ r t e v := by
    refine ⟨fun z => ⟨le_max_left ..,max_le he (min_le_left ..)⟩,?_,?_⟩
    · intro z hz
      simp [v,plateCap,hf.2.1 z hz,max_eq_right he]
    · intro z hz
      simp [v,plateCap,hf.2.2 z hz,min_eq_right he]
  have hvG : plateGrad B v = G := by
    have hl : plateScore n B v ≤ plateScore n B u := by
      rw [plateScore_int hv,plateScore_int hu]
      exact mul_le_mul_of_nonneg_left (integral_mono (plateDensity_int hv B n)
        (plateDensity_int hu B n) (cap_density n hs hu)) (by positivity)
    rw [plateScore_flux B n hv,plateScore_flux B n hu,hG] at hl
    have hm := le_of_mul_le_mul_left hl (by positivity : (0:ℝ) < 3/(2*Real.pi))
    have ht' := (fluxEnergy_taylor n (plateGrad B v) G).1
    rw [h.2 v ⟨⟨_,hv⟩,hp.2⟩] at ht'
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith only [ht',hm]
  exact ⟨v,hv,hp,hvG,fun _ _ hw hw' => platePair_of_gradient h hv hvG ⟨⟨_,hw⟩,hw'.2⟩⟩

end Neumann
