module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import BoundarySlope
public import DipolePatch
public import DipoleVolume

@[expose] public section

/-!
# Energy of the nonlinear dipole repair

Strict differentiability controls the two-point remainder throughout a
shrinking support. The cutoff preserves this small Lipschitz estimate.
A weighted norm inequality absorbs its energy into an arbitrarily small
increase of the linear dipole cost.
-/

open Set Metric Filter MeasureTheory
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b h r L δ η : ℝ} {v : V}

private theorem patch_linear_error {g : V → ℝ} {A : V →L[ℝ] ℝ}
    (hg : HasStrictFDerivAt g A v) (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x y : V, dist x v ≤ L*h → dist y v ≤ L*h →
      |(A x - g x) - (A y - g y)| ≤ δ * dist x y := by
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (hg.isLittleO.def hδ)
  have hs : ∀ᶠ h in 𝓝 (0 : ℝ), L*h < ρ :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hρ)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs] with h hh
  intro x y hx hy
  have hm : (x,y) ∈ ball (v,v) ρ := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (hx.trans_lt hh) (hy.trans_lt hh)
  have hu : ‖g x - g y - A (x-y)‖ ≤ δ * ‖x-y‖ := hsub hm
  rw [map_sub, Real.norm_eq_abs, abs_sub_comm] at hu
  rw [sub_sub_sub_comm, dist_eq_norm]
  exact hu

private theorem patch_young {f g : V → ℝ} {K M : ℝ≥0} (hδ : 0 < δ)
    (hf : LipschitzOnWith K f (closedBall 0 B)) (hg : LipschitzOnWith M g (closedBall 0 B)) :
    dirichlet B (f-g) ≤ (1+δ)*dirichlet B f + (1+1/δ)*dirichlet B g := by
  have mf := ball_gradient_memLp hf
  have mg := ball_gradient_memLp hg
  let u := mf.toLp (gradient f)
  let w := mg.toLp (gradient g)
  rw [ball_sub_energy hf hg, ← ball_gradient_energy mf, ← ball_gradient_energy mg,
    ← ball_gradient_pairing mg mf, real_inner_comm, ← norm_sub_sq_real]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u w) 2).trans ?_
  change (‖u‖ + ‖w‖)^2 ≤ (1+δ)*‖u‖^2 + (1+1/δ)*‖w‖^2
  field_simp
  nlinarith only [sq_nonneg (δ * ‖u‖ - ‖w‖)]

private theorem patch_remainder_energy (hr : 1 < r) (hrL : r < L)
    (hh : 0 < h) (hδ : 0 < δ) {e : V → ℝ}
    (hl : ∀ x y, |e x - e y| ≤ (1 + gateSlope r L * L)*δ*h^2*dist x y)
    (hs : ∀ x, L*h ≤ dist x v → e x = 0) :
    dirichlet B e ≤ 128*(1 + gateSlope r L * L)^2 * L^7 * δ^2 * h^7 := by
  have hL : 0 < L := by linarith
  have hK : 0 ≤ gateSlope r L := div_nonneg (by norm_num) (dipoleGate_denom hr hrL).le
  have hscale : h^2 ≤ (L*h)^2 :=
    pow_le_pow_left₀ hh.le (le_mul_of_one_le_left hh.le (by linarith)) 2
  refine le_trans (local_cost (v := v) (K := (1+gateSlope r L * L)*δ)
    (mul_pos hL hh) (by positivity) ?_ ?_) (by ring_nf; exact le_rfl)
  · intro x y _ _
    exact (hl x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscale (by positivity)) dist_nonneg)
  · intro x hx _
    exact hs x (by linarith [mul_pos hL hh])

private theorem patch_mem_lip {g : V → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ x y, |g x - g y| ≤ K * dist x y) :
    LipschitzOnWith ⟨K,hK⟩ g (closedBall 0 B) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  rw [Real.dist_eq]
  exact hg x y

private theorem patch_absorb (Z U : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ (1+δ)*Z + (1+1/δ)*U*δ^2 < Z+η := by
  have hp : ∀ᶠ δ in 𝓝 (0 : ℝ), (1+δ)*Z + (δ^2+δ)*U < Z+η :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hη)
  obtain ⟨δ,hδ,hl⟩ := (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧
      (1+δ)*Z + (δ^2+δ)*U < Z+η from
    (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds hp)).exists
  refine ⟨δ,hδ,?_⟩
  rwa [show (1+1/δ)*U*δ^2 = (δ^2+δ)*U by field_simp]

/-- First-order Taylor approximation at one pole preserves the leading
energy of the dipole cutoff. -/
private theorem patch_core_cost (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ = b)
    (hr : 1 < r) (hrL : r < L) (hη : 0 < η) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      dirichlet B (dipolePatchCore h r L v (smoothPart B v (-v))) ≤
        (3*(r^3*L^3/(L^3-r^3))*(poleSlope B b)^2 + η)*h^7 := by
  let g := smoothPart B v (-v)
  let A := fderiv ℝ g v
  let Z := 3*(r^3*L^3/(L^3-r^3))*(poleSlope B b)^2
  let U := 128*(1 + gateSlope r L * L)^2 * L^7
  obtain ⟨δ,hδ,hsmall⟩ := patch_absorb Z U hη
  have hvB : ‖v‖ < B := hv.trans_lt hbB
  have hnB : ‖-v‖ < B := by rwa [norm_neg]
  have hne : v ≠ -v := dist_pos.mp (by rw [opposite_dist hv]; positivity)
  have hd : ContDiffAt ℝ 1 g v := (part_joint hvB hnB hvB hne).comp v
    (f := fun x => ((v,-v),x)) (by fun_prop)
  have hlin : HasStrictFDerivAt g A v := hd.hasStrictFDerivAt_fderiv (by norm_num)
  have hB : ∀ᶠ h in 𝓝 (0 : ℝ), ‖v‖ + L*h < B :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hvB)
  filter_upwards [patch_linear_error hlin hδ L, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hB] with h herr hh hB'
  have hp : 0 < h := hh
  let f := dipolePatchCore h r L v A
  let e := dipolePatchCore h r L v (fun x => A x - g x)
  have hsplit : dipolePatchCore h r L v g = f - e := by
    funext x
    simp only [Pi.sub_apply, f, e, dipolePatchCore]
    ring
  have hL : 0 < L := by linarith
  have hK : 0 ≤ gateSlope r L := div_nonneg (by norm_num) (dipoleGate_denom hr hrL).le
  have hA : ∀ x y : V, dist x v ≤ L*h → dist y v ≤ L*h →
      |A x - A y| ≤ ‖A‖ * dist x y := by
    intro x y _ _
    simpa only [map_sub, Real.norm_eq_abs, dist_eq_norm] using A.le_opNorm (x-y)
  have hf := patch_mem_lip (B := B) (by positivity : 0 ≤ (1+gateSlope r L * L)*‖A‖*h^2)
    (dipolePatchCore_lip hr hrL hp (norm_nonneg A) hA)
  have he : ∀ x y, |e x - e y| ≤ (1+gateSlope r L * L)*δ*h^2*dist x y :=
    dipolePatchCore_lip hr hrL hp hδ.le herr
  have hE := patch_mem_lip (B := B) (by positivity : 0 ≤ (1+gateSlope r L * L)*δ*h^2) he
  have hcost : dirichlet B f = Z*h^7 := by
    have hnorm : ‖A‖ = poleSlope B b := fieldSize_antipodal hb hbB hv
    unfold f Z
    rw [dipolePatchCore_dirichlet v A hr hrL hp hB', hnorm]
  have herrE : dirichlet B e ≤ U * δ^2 * h^7 :=
    patch_remainder_energy (v := v) hr hrL hp hδ he
      (fun _ hx => dipolePatchCore_zero hr hrL hp hx)
  rw [hsplit]
  calc
    dirichlet B (f-e) ≤ (1+δ)*dirichlet B f + (1+1/δ)*dirichlet B e := patch_young hδ hf hE
    _ ≤ (1+δ)*(Z*h^7) + (1+1/δ)*(U*δ^2*h^7) := by
      rw [hcost]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left herrE (by positivity))
    _ = ((1+δ)*Z + (1+1/δ)*U*δ^2)*h^7 := by ring
    _ ≤ (Z+η)*h^7 := mul_le_mul_of_nonneg_right hsmall.le (by positivity)

/-- Total energy of the two-center repair for any fixed cutoff parameters. -/
theorem dipolePatch_cost (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ = b)
    (hr : 1 < r) (hrL : r < L) (hη : 0 < η) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), dirichlet B (dipolePatch B h r L v) ≤
      (6*(r^3*L^3/(L^3-r^3))*(poleSlope B b)^2 + η)*h^7 := by
  have hn : ‖-v‖ = b := by rwa [norm_neg]
  have hleft := patch_core_cost hb hbB hv hr hrL (half_pos hη)
  have hright := patch_core_cost hb hbB hn hr hrL (half_pos hη)
  simp only [neg_neg] at hright
  have hs₁ : ∀ᶠ h in 𝓝 (0 : ℝ), L*h < b :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hb)
  have hs₂ : ∀ᶠ h in 𝓝 (0 : ℝ), b+L*h < B :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hbB)
  have hs := hs₁.and hs₂
  filter_upwards [hleft, hright, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hs]
    with h hl hu hh hsmall
  rw [dipolePatch_dirichlet_split hb hbB hv hr hrL hh hsmall.1 hsmall.2]
  exact (add_le_add hl hu).trans_eq (by ring)

end Neumann
