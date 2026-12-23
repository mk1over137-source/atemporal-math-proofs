module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiOuterPlanes

@[expose] public section

/-!
Combine the sites and a finite collection of supporting planes into a compact polytope. Verify
the three distance thresholds before applying the volume bound.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space

/-- Competitor sites in normalized coordinates with positive relative radii and pairwise
separation. -/
structure Obstacles (ι : Type) where
  /-- Displacement from the central site in units of its radius. -/
  p : ι → R3
  /-- Radius of each competitor divided by the radius of the central site. -/
  r : ι → ℝ
  pos : ∀ i, 0 < r i
  unit : ∀ i, 2 ≤ ‖p i‖
  sep : ∀ i, 2*r i ≤ ‖p i‖
  pair : ∀ i j, i ≠ j → 2*max (r i) (r j) ≤ ‖p i-p j‖

variable {ι : Type} (F : Obstacles ι)

/-- Unit direction toward a competitor. -/
def planeDir (i : ι) := ‖F.p i‖⁻¹ • F.p i

/-- Distance from the origin to the comparison plane for a competitor. -/
def planeHeight (i : ι) := height ‖F.p i‖ (F.r i)

/-- The displacement from the origin is nonzero by separation, so its normalization has unit
length. -/
theorem planeDir_unit (i : ι) : ‖planeDir F i‖ = 1 :=
  unit_normal ((by norm_num : (0:ℝ) < 2).trans_le (F.unit i))

/-- Every comparison half-space contains the unit ball. -/
theorem planeHeight_lower (i : ι) : 1 ≤ planeHeight F i :=
  height_ge_one (F.pos i) (F.unit i) (F.sep i)

/-- Equality on a comparison plane supplies the active constraint for the distance estimates. -/
theorem plane_active (y : R3) (i : ι)
    (he : ⟪y, planeDir F i⟫ = planeHeight F i) :
    Active y (F.p i) (F.r i) := by
  refine ⟨F.pos i,F.unit i,F.sep i,?_⟩
  have hp := (show (0:ℝ) < 2 by norm_num).trans_le (F.unit i)
  rw [planeDir,planeHeight,real_inner_smul_right,height,eq_div_iff (by positivity)] at he
  calc
    _ = ‖F.p i‖⁻¹ * ⟪y,F.p i⟫ * (2*‖F.p i‖) := by field_simp
    _ = _ := he

/-- Verify the volume criterion for the compact intersection. Below the vertex threshold
every active plane comes from an obstacle, so pairwise separation gives the edge and
vertex bounds. At or above the threshold both bounds hold directly. -/
private lemma outer_poly_volume [Finite ι] (hv : PolyVolume)
    {κ : Type} [Finite κ] (u : ι ⊕ κ → R3) (b : ι ⊕ κ → ℝ)
    (hn : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 1 ≤ b i)
    (hc : IsCompact {y : R3 | ∀ i, ⟪y,u i⟫ ≤ b i})
    (hact : ∀ y : R3, ‖y‖^2 < 3/2 → ∀ i, ⟪y,u i⟫ = b i →
      ∃ j : ι, i = Sum.inl j ∧ Active y (F.p j) (F.r j)) :
    1/0.78 ≤ raw.space.real {y : R3 | ∀ i, ⟪y,u i⟫ ≤ b i} := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  apply hv u b hc
  · intro y hy i
    rw [mem_closedBall,dist_zero_right] at hy
    exact (inner_unit (hn i)).trans (hy.trans (hb i))
  · intro y _ i hi
    have h : 1 ≤ ‖y‖ := (hb i).trans (hi.ge.trans (inner_unit (hn i)))
    exact one_le_pow₀ h
  · intro y _ i j hij hi hj
    rcases le_or_gt (3/2:ℝ) (‖y‖^2) with h|h
    · linarith
    obtain ⟨p,rfl,hp⟩ := hact y h i hi
    obtain ⟨q,rfl,hq⟩ := hact y h j hj
    exact edge_distance hp hq (F.pair p q (fun e => hij (congrArg Sum.inl e)))
  intro y _ i j k hij hik hjk hi hj hk
  rcases le_or_gt (3/2:ℝ) (‖y‖^2) with h|h
  · exact h
  obtain ⟨p,rfl,hp⟩ := hact y h i hi
  obtain ⟨q,rfl,hq⟩ := hact y h j hj
  obtain ⟨v,rfl,hv'⟩ := hact y h k hk
  exact vertex_distance hp hq hv' (F.pair p q (fun e => hij (congrArg Sum.inl e)))
    (F.pair p v (fun e => hik (congrArg Sum.inl e)))
    (F.pair q v (fun e => hjk (congrArg Sum.inl e)))

/-- Contraction takes each weak comparison-plane inequality to a strict one. Within
the outer sphere this gives strict separation in weighted distance. -/
private lemma contracted_distance {l : ℝ} (hl : 0 < l) (hu : l < 1) {y : R3}
    (hly : ‖l • y‖ ≤ outerR) (i : ι) (hy : ⟪y, planeDir F i⟫ ≤ planeHeight F i) :
    ‖l • y‖ < ‖l • y - F.p i‖ / F.r i := by
  apply weighted_strict (F.pos i) hly
  have hp := (show (0:ℝ) < 2 by norm_num).trans_le (F.unit i)
  have h1 : ⟪l • y, planeDir F i⟫ < planeHeight F i := by
    rw [real_inner_smul_left]
    exact (mul_le_mul_of_nonneg_left hy hl.le).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_one.trans_le (planeHeight_lower F i)) hu)
  rw [planeDir,real_inner_smul_right,planeHeight,height,lt_div_iff₀ (by positivity)] at h1
  calc
    _ = ‖F.p i‖⁻¹ * ⟪l • y,F.p i⟫ * (2*‖F.p i‖) := by field_simp
    _ < _ := h1

/-- Intersect the half-spaces with finitely many tangents to the outer
sphere. Inside the truncating radius, only the original planes can be active. -/
theorem outer_poly [Finite ι] (hv : PolyVolume) {l : ℝ} (hl : 0 < l) (hu : l < 1) :
    ∃ P : Set R3, 1/0.78 ≤ raw.space.real P ∧ ∀ y ∈ P,
      ‖l • y‖ ≤ outerR ∧ ∀ i, ‖l • y‖ < ‖l • y - F.p i‖ / F.r i := by
  obtain ⟨W,hw⟩ := finite_planes hu
  let u : ι ⊕ ↥W → R3 := Sum.elim (planeDir F) (fun v => v.val.val)
  let b : ι ⊕ ↥W → ℝ := Sum.elim (planeHeight F) (fun _ => outerR)
  let P := {y : R3 | ∀ i, ⟪y,u i⟫ ≤ b i}
  have hn (i) : ‖u i‖ = 1 := by
    cases i with
    | inl i => exact planeDir_unit F i
    | inr v => simp [u]
  have hb (i) : 1 ≤ b i := by
    cases i with
    | inl i => exact planeHeight_lower F i
    | inr _ => exact outerR_one
  have hnorm (y : R3) (hy : y ∈ P) : l * ‖y‖ ≤ outerR :=
    hw y (fun v => hy (.inr v))
  have hc : IsCompact P := by
    apply (isCompact_closedBall (0:R3) (outerR/l)).of_isClosed_subset
    · unfold P
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    intro y hy
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ hl,mul_comm]
    exact hnorm y hy
  have hact (y : R3) (hy : ‖y‖^2 < 3/2) (i) (he : ⟪y,u i⟫ = b i) :
      ∃ j : ι, i = Sum.inl j ∧ Active y (F.p j) (F.r j) := by
    cases i with
    | inl j => exact ⟨j,rfl,plane_active F y j he⟩
    | inr v =>
      have ht : outerR ≤ ‖y‖ := he.ge.trans (inner_unit (hn (.inr v)))
      have hg := pow_le_pow_left₀ (zero_le_one.trans outerR_one) ht 2
      rw [outerR_sq] at hg
      exact (hy.not_ge hg).elim
  refine ⟨P, outer_poly_volume F hv u b hn hb hc hact, ?_⟩
  intro y hy
  have hly : ‖l • y‖ ≤ outerR := by
    rw [norm_smul,Real.norm_of_nonneg hl.le]
    exact hnorm y hy
  exact ⟨hly, fun i => contracted_distance F hl hu hly i (hy (.inl i))⟩

end YongLi
