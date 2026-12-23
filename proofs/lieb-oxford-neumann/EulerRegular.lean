module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import EulerTrace
public import StreamField

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}
local notation "L²[" R "]" => Lp V 2 (volume.restrict (ball (0:V) R))

variable {b : ℝ}

/-- Regularity of the unique limiting gradient. It is enough to identify
the axial and radial components on the two transition annuli. -/
structure GradientMatch (G : L²[B]) (e : V) (D : MeridianData B r t δ) (P : V → V) : Prop where
  continuous : ContinuousOn P (plateRegion B r t δ e)
  agree : ∀ᵐ x ∂volume.restrict (ball (0:V) B), x ∈ plateRegion B r t δ e → G x = P x
  components : ∀ c, c = r ∨ c = -t → ∀ x ∈ D.annulus e c,
    let p := MeridianData.coords (x-c • e) e
    let a := D.sliceGrad c p
    ‖P x‖^2 = a.1^2+a.2^2 ∧ ⟪P x,e⟫_ℝ = a.2 ∧
    ⟪P x,x-c • e⟫_ℝ / ‖x-c • e‖ = ((MeridianData.sweep c p).1 / p.1)*a.1 + p.2*a.2

theorem plateEuler_static {G : L²[B]} (h : plateEuler B s δ r t e n G)
    (he : ‖e‖ = 1) (hs : 2*δ ≤ s) (M : MeridianField B r t δ n) {P : V → V}
    (hp : GradientMatch G e M.data P) :
    Nonempty (StaticPlate B s δ r t e n) := by
  obtain ⟨K,hK⟩ := plateEuler_bound h hp.continuous hp.agree
  have hr : ‖r • e‖ + δ ≤ B := by
    rw [norm_smul,he, mul_one,Real.norm_of_nonneg M.hr]
    exact M.hrB.le
  have ht : ‖(-t) • e‖ + δ ≤ B := by
    rw [norm_smul,he,mul_one,norm_neg,Real.norm_of_nonneg M.ht]
    exact M.htB.le
  obtain ⟨u,hu,hv,hG,hw⟩ := plateEuler_recover h M.hδ hs hr ht hK
  refine ⟨⟨u,_,hu,hv,hw,M,?_⟩⟩
  intro c hc x hx
  have hm := meridian_material M.data he hc hx
  have hh : ContinuousAt P x := hp.continuous.continuousAt (mem_of_superset hm inter_subset_left)
  have hP : gradient u =ᵐ[volume.restrict (plateRegion B r t δ e ∩ ball (0:V) B)] P := by
    have ha : gradient u =ᵐ[volume.restrict (ball (0:V) B)] ⇑G := by
      rw [← hG]
      exact (plateGrad_ae B hu).symm
    have h₁ := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right (s := plateRegion B r t δ e)) ha
    have h₂ := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right (s := plateRegion B r t δ e)) hp.agree
    filter_upwards [h₁,h₂,ae_restrict_mem
      ((plateRegion_compact B r t δ e).measurableSet.inter measurableSet_ball)]
      with y hy hz hm'
    exact hy.trans (hz hm'.1)
  have hd := (weakMin_hasGradientAt hu hm hh hP).hasFDerivAt.fderiv
  simp only [hd,LinearIsometryEquiv.norm_map,InnerProductSpace.toDual_apply_apply]
  exact hp.components c hc x hx

/-- The analytic hypothesis at continuous regularity, including the
meridian stress. No choice of a minimizing function is required. -/
def plateRegularity (b B s : ℝ) (e : V) : Prop :=
  ∀ δ r t : ℝ, 0 < δ → 2*δ < s → b+δ < B →
    0 ≤ r → r ≤ b → 0 ≤ t → t ≤ b → s ≤ r+t →
    ∀ n (G : L²[B]), plateEuler B s δ r t e n G →
      ∃ (M : MeridianField B r t δ n) (P : V → V), GradientMatch G e M.data P

/-- A classical sufficient condition without an assumed stress primitive.
This asks for C¹ extensions of the two meridian components. -/
def plateClassical (b B s : ℝ) (e : V) : Prop :=
  ∀ δ r t : ℝ, 0 < δ → 2*δ < s → b+δ < B →
    0 ≤ r → r ≤ b → 0 ≤ t → t ≤ b → s ≤ r+t →
    ∀ n (G : L²[B]), plateEuler B s δ r t e n G →
      ∃ (M : StreamField B r t δ n) (P : V → V), GradientMatch G e M.field.data P

theorem plateClassical_regular (h : plateClassical b B s e) : plateRegularity b B s e := by
  intro δ r t hδ hs hB hr hrb ht htb hst n G hg
  obtain ⟨M,P,hP⟩ := h δ r t hδ hs hB hr hrb ht htb hst n G hg
  exact ⟨M.field,P,hP⟩

theorem fixedPlateInput_of_regular (he : ‖e‖ = 1) (h : plateRegularity b B s e) :
    fixedPlateInput b B s e := by
  intro δ r t hδ hs hB hr hrb ht htb hst n
  obtain ⟨G,hg⟩ := plateEuler_exists B n he hs.le hst
  obtain ⟨M,P,hP⟩ := h δ r t hδ hs hB hr hrb ht htb hst n G hg
  exact plateEuler_static hg he hs.le M hP

theorem fixedPlateInput_of_classical (he : ‖e‖ = 1) (h : plateClassical b B s e) :
    fixedPlateInput b B s e :=
  fixedPlateInput_of_regular he (plateClassical_regular h)

end Neumann
