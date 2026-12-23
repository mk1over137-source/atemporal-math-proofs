module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FluxEnergy
public import WeakMin

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

theorem plateScore_flux (B : ℝ) (n : ℕ) (hf : LipschitzWith K f) :
    plateScore n B f = 3/(2*Real.pi) * fluxEnergy n (plateGrad B f) := by
  rw [plateScore_int hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [plateGrad_ae B hf] with x h
  rw [h,gradient,LinearIsometryEquiv.norm_map]
  rfl

private theorem affine_lip (τ : ℝ) (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    LipschitzWith (K + ‖τ‖₊*(L+K)) (f + τ • (g-f)) := by
  apply hf.add
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h : dist ((g-f) x) ((g-f) y) ≤ ↑(L+K) * dist x y := (hg.sub hf).dist_le_mul x y
  rw [dist_eq_norm] at h
  simp only [Pi.smul_apply,dist_eq_norm,← smul_sub,norm_smul,NNReal.coe_mul,
    coe_nnNorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using h) (norm_nonneg _)

theorem affinePlate_line (τ : ℝ) (hf : affinePlate s δ r t e f) (hg : affinePlate s δ r t e g) :
    affinePlate s δ r t e (f + τ • (g-f)) := by
  obtain ⟨_,h₁⟩ := hf.1
  obtain ⟨_,h₂⟩ := hg.1
  refine ⟨⟨_,affine_lip τ h₁ h₂⟩,?_,?_⟩
  · intro z hz
    simp [hf.2.1 z hz,hg.2.1 z hz]
  · intro z hz
    simp [hf.2.2 z hz,hg.2.2 z hz]

theorem plateGrad_line (B τ : ℝ) (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    plateGrad B (f + τ • (g-f)) = plateGrad B f + τ • (plateGrad B g - plateGrad B f) := by
  apply Lp.ext
  filter_upwards [plateGrad_ae B (affine_lip τ hf hg),plateGrad_ae B hf,plateGrad_ae B hg,
    Lp.coeFn_add (plateGrad B f) (τ • (plateGrad B g - plateGrad B f)),
    Lp.coeFn_smul τ (plateGrad B g - plateGrad B f), Lp.coeFn_sub (plateGrad B g) (plateGrad B f),
    ae_restrict_of_ae hf.ae_differentiableAt,ae_restrict_of_ae hg.ae_differentiableAt]
      with x hw hfx hgx ha hm hs hu hv
  rw [hw,ha,Pi.add_apply,hm,Pi.smul_apply,hs,Pi.sub_apply,hfx,hgx]
  rw [gradient,(hu.hasFDerivAt.add ((hv.hasFDerivAt.sub hu.hasFDerivAt).const_smul τ)).fderiv,
    map_add,map_smul,map_sub]
  rfl

variable {μ : Measure V}
theorem fluxEnergy_stationary (n : ℕ) (G Y : Lp V 2 μ)
    (hm : ∀ τ : ℝ, fluxEnergy n G ≤ fluxEnergy n (G + τ • Y)) :
    ⟪fluxL2 n G,Y⟫_ℝ = 0 := by
  let a := ⟪fluxL2 n G,Y⟫_ℝ
  let b := ((n:ℝ)+2)/2*‖Y‖^2
  have h : IsMinOn (fun τ : ℝ => τ*a + τ^2*b) univ 0 := by
    apply isMinOn_univ_iff.mpr
    intro τ
    have hi := (fluxEnergy_taylor n (G + τ • Y) G).2
    rw [add_sub_cancel_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs] at hi
    dsimp only [a,b]
    linarith only [hi,hm τ]
  have hd : HasDerivAt (fun τ : ℝ => τ*a + τ^2*b) a 0 := by
    convert! ((hasDerivAt_id' (0:ℝ)).mul_const a).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const b) using 1
    norm_num
  exact (h.isLocalMin univ_mem).hasDerivAt_eq_zero hd

end Neumann
