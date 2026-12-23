module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateVariation
public import PlateWeak

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "H" => ℝ × ℝ
variable {B b s δ r t c σ τ : ℝ} {e v x : V} {f : V → ℝ} {n : ℕ} {K : ℝ≥0}

local notation "X" => (ℝ × ℝ) × (ℝ × ℝ)
variable {y : X}

/-- The remaining fixed-center input. No motion, optimality, variation,
budget compactness or limiting inequality occurs in these data. -/
structure StaticPlate (B s δ r t : ℝ) (e : V) (n : ℕ) where
  /-- Lipschitz function satisfying the two plate constraints and the weak equation. -/
  u : V → ℝ
  /-- Global Lipschitz bound for the plate function. -/
  bound : ℝ≥0
  lip : LipschitzWith bound u
  plates : plateTest s δ r t e u
  weak : ∀ (J : ℝ≥0) (g : V → ℝ), LipschitzWith J g → plateTest s δ r t e g →
    (∫ x in ball (0:V) B, platePair n u g x) = 0
  /-- Meridian field representing the gradient components on the transition shells. -/
  field : MeridianField B r t δ n
  components : ∀ c, c = r ∨ c = -t → ∀ x ∈ field.data.annulus e c,
    let p := MeridianData.coords (x-c • e) e
    let a := field.data.sliceGrad c p
    let A := fderiv ℝ u x
    ‖A‖^2 = a.1^2+a.2^2 ∧ A e = a.2 ∧
    A (x-c • e) / ‖x-c • e‖ = ((MeridianData.sweep c p).1 / p.1)*a.1 + p.2*a.2

/-- Existence of static plate data at every allowed placement and penalty index. -/
def fixedPlateInput (b B s : ℝ) (e : V) : Prop :=
  ∀ δ r t : ℝ, 0 < δ → 2*δ < s → b+δ < B →
    0 ≤ r → r ≤ b → 0 ≤ t → t ≤ b → s ≤ r+t →
    ∀ n, Nonempty (StaticPlate B s δ r t e n)

theorem static_plate_min (S : StaticPlate B s δ r t e n) (J : ℝ≥0) (g : V → ℝ)
    (hg : LipschitzWith J g) (hv : plateTest s δ r t e g) :
    plateScore n B S.u ≤ plateScore n B g :=
  plateScore_le_of_weak S.lip hg (platePair_integrable S.lip hg B n) (S.weak J g hg hv)

/-- Construction of the old interface with the concrete closed set.
A separate fixed-center solution is used at the limiting radii. -/
theorem fixedPlateInput_poles (he : ‖e‖ = 1) (H0 : fixedPlateInput b B s e) :
    poleHypotheses b B s e := by
  intro δ r t hδ hs hB hr hrb ht htb hst
  have hB' : 0 ≤ B := by linarith
  refine ⟨⟨plateSet platePenalty b B s δ r t e,plateSet_compact ..,?_,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨⟨ha,hd⟩,hE,hH⟩ := plateSet_box hx
    exact ⟨ha,hd,hE.1,hH.1⟩
  · intro f hf
    exact ⟨_,le_rfl,plateSet_trial platePenalty hB' hrb htb hf⟩
  · intro x hx hz
    exact plateSet_recover hB.le hδ hs.le hr ht he hx hz
  · intro n x hx hm
    obtain ⟨ha,hd⟩ := (plateSet_box hx).1
    obtain ⟨S⟩ := H0 δ x.1.1 x.1.2 hδ hs hB (hr.trans ha.1) ha.2 (ht.trans hd.1) hd.2
      (hst.trans (add_le_add ha.1 hd.1)) n
    have hscore := plateSet_min_le hB' hs.le hrb htb hst he hm
    have hslice : S.field.data.Slice S.field.law n e S.u := ⟨fun _ => rfl,S.components⟩
    exact ⟨S.field.data,S.field.data.traction_integrable S.field.law (.inl rfl),
      S.field.data.traction_integrable S.field.law (.inr rfl),
      plateSet_variation he hx hm hscore S.field.data S.field.law S.lip S.plates hslice
        (static_plate_min S)⟩

theorem antipodal_of_fixed_plates (hb : 0 < b) (hbB : b < B) (hs : 0 < s)
    (he : ‖e‖ = 1) (h : s < 2*b → fixedPlateInput b B s e)
    (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (hv : ‖v‖ ≤ b) {w : V} (hw : ‖w‖ ≤ b) (hd : f v - f w = s) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ z, g z ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g ≤ dirichlet B f :=
  antipodal_closed hb hbB hs he (fun hi => fixedPlateInput_poles he (h hi)) hf hv hw hd

theorem pinned_of_fixed_plates (hb : 0 < b) (hbB : b < B)
    (hs : 0 < s) (hsb : s ≤ 2*b) (he : ‖e‖ = 1)
    (h : s < 2*b → fixedPlateInput b B s e) (D : ∀ n, FiniteData b B n) :
    Tendsto (fun n => s^3 / sInf (pinnedCosts (D n) (b • e) ((-b) • e) s))
      atTop (𝓝 (gapEnvelope b B s)) :=
  antipodal_pinned_limit hb hbB hs hsb he (fun hi => fixedPlateInput_poles he (h hi)) D

end Neumann
