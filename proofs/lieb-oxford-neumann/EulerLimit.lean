module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import EulerTest

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}
local notation "L²[" R "]" => Lp V 2 (volume.restrict (ball (0:V) R))

/-- Membership in the strong gradient closure and the unscaled weak equation. -/
def plateEuler (B s δ r t : ℝ) (e : V) (n : ℕ) (G : L²[B]) : Prop :=
  (∃ u : ℕ → V → ℝ, (∀ i, affinePlate s δ r t e (u i)) ∧
    Tendsto (fun i => plateGrad B (u i)) atTop (𝓝 G)) ∧
  ∀ g, affinePlate s δ r t e g → ⟪fluxL2 n G,plateGrad B g - G⟫_ℝ = 0

private theorem flux_min_line {G : L²[B]} {u : ℕ → V → ℝ} {a : ℝ}
    (hu : ∀ i, affinePlate s δ r t e (u i))
    (ht : Tendsto (fun i => plateScore n B (u i)) atTop (𝓝 a))
    (hl : ∀ g, affinePlate s δ r t e g → a ≤ plateScore n B g)
    (hG : Tendsto (fun i => plateGrad B (u i)) atTop (𝓝 G))
    (hg : affinePlate s δ r t e g) (τ : ℝ) :
    fluxEnergy n G ≤ fluxEnergy n (G + τ • (plateGrad B g - G)) := by
  let c : ℝ := 3/(2*Real.pi)
  have ha : a = c * fluxEnergy n G := by
    apply tendsto_nhds_unique ht
    refine (((fluxEnergy_continuous n _).continuousAt.tendsto.comp hG).const_mul c).congr ?_
    intro i
    obtain ⟨_,hi⟩ := (hu i).1
    exact (plateScore_flux B n hi).symm
  have hv := hG.add ((tendsto_const_nhds (x := plateGrad B g) |>.sub hG).const_smul τ)
  apply le_of_mul_le_mul_left _ (show 0 < c by unfold c; positivity)
  rw [← ha]
  apply ge_of_tendsto (((fluxEnergy_continuous n _).continuousAt.tendsto.comp hv).const_mul c)
  filter_upwards with i
  obtain ⟨_,hi⟩ := (hu i).1
  obtain ⟨_,hj⟩ := hg.1
  have h := affinePlate_line τ (hu i) hg
  obtain ⟨_,hk⟩ := h.1
  have he := hl _ h
  rw [plateScore_flux B n hk,plateGrad_line B τ hi hj] at he
  exact he

theorem plateEuler_exists_of_trial (B : ℝ) (n : ℕ) (h0 : affinePlate s δ r t e f) :
    ∃ G : L²[B], plateEuler B s δ r t e n G := by
  obtain ⟨u,G,a,hu,ht,hl,hG⟩ := weakMin_exists B n h0
  exact ⟨G,⟨u,hu,hG⟩,fun _ hg => fluxEnergy_stationary n G _
    (flux_min_line hu ht hl hG hg)⟩

theorem plateEuler_exists (B : ℝ) (n : ℕ) (he : ‖e‖ = 1)
    (hs : 2*δ ≤ s) (hst : s ≤ r+t) :
    ∃ G : L²[B], plateEuler B s δ r t e n G := by
  let w := (-t) • e
  have hl : LipschitzWith 1 (fun z => dist z w) :=
    LipschitzWith.of_dist_le_mul fun z y => by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_dist_sub_le z y w
  have hd : s ≤ dist (r • e) w - dist w w := by
    rw [dist_self,sub_zero,dist_eq_norm,show r • e - w = (r+t) • e by unfold w; module,
      norm_smul,he,mul_one,Real.norm_eq_abs]
    exact hst.trans (le_abs_self _)
  obtain ⟨u,hu,_⟩ := pole_clip (v := r • e) (w := w) B hl hd hs
  exact plateEuler_exists_of_trial B n (f := u) ⟨⟨1,hu.1⟩,hu.2.2⟩

theorem plateEuler_other {G H : L²[B]} (h : plateEuler B s δ r t e n G)
    (h' : plateEuler B s δ r t e n H) : ⟪fluxL2 n G,H-G⟫_ℝ = 0 := by
  obtain ⟨v,hv,ht⟩ := h'.1
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := fluxL2 n G)).inner (𝕜 := ℝ)
    (ht.sub_const G))
  exact (tendsto_const_nhds (x := (0:ℝ))).congr (fun i => (h.2 _ (hv i)).symm)

theorem plateEuler_unique {G H : L²[B]} (h : plateEuler B s δ r t e n G)
    (h' : plateEuler B s δ r t e n H) : G = H := by
  have h1 := (fluxEnergy_taylor n H G).1
  have h2 := (fluxEnergy_taylor n G H).1
  rw [plateEuler_other h h',norm_sub_rev] at h1
  rw [plateEuler_other h' h] at h2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [h1,h2]

theorem platePair_of_gradient {G : L²[B]} (h : plateEuler B s δ r t e n G)
    (hf : LipschitzWith K f) (hG : plateGrad B f = G)
    (hg : affinePlate s δ r t e g) :
    (∫ x in ball (0:V) B, platePair n f g x) = 0 := by
  subst G
  obtain ⟨_,hg'⟩ := hg.1
  refine Eq.trans ?_ (h.2 _ hg)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [plateGrad_ae B hf,plateGrad_ae B hg',
    Lp.coeFn_sub (plateGrad B g) (plateGrad B f),
    (plateFlux_mem n (plateGrad B f)).coeFn_toLp] with x hu hv hs hy
  rw [fluxL2,hy,hs,Pi.sub_apply,hu,hv,plateFlux,real_inner_smul_left,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm]
  simp only [gradient,LinearIsometryEquiv.norm_map,InnerProductSpace.toDual_symm_apply,platePair]

end Neumann
