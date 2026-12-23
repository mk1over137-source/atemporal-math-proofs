module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiPolyFace
public import LiPolyRay
public import LiPolyDisjointBase
public import LiPolyFinite

@[expose] public section

/-!
Follow rays through nested faces until three constraints are tight. Excluding a null set lets
each successive ray start away from its endpoint.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space


/-- The singular directions for two successive face selections lie in a
finite union of planes. In particular an endpoint on its own nearest face
can be discarded before invoking the next ray construction. -/
theorem skip_stops {ι : Type} [Fintype ι] (p : ι → R3) (q : ι → ι → R3) :
    ∀ᵐ x ∂ν, x ≠ 0 ∧ (∀ i, x ∉ Submodule.span ℝ ({p i,0} : Set R3)) ∧
      ∀ i j, x ∉ Submodule.span ℝ ({p i,q i j} : Set R3) := by
  have hn (s t : R3) : ∀ᵐ x ∂ν, x ∉ Submodule.span ℝ ({s,t} : Set R3) := by
    rw [ae_iff]
    simp only [not_not]
    exact span_pair_zero _ _
  have hp : ∀ᵐ x ∂ν, ∀ i, x ∉ Submodule.span ℝ ({p i,0} : Set R3) :=
    ae_all_iff.mpr fun i => hn _ _
  have hq : ∀ᵐ x ∂ν, ∀ i j, x ∉ Submodule.span ℝ ({p i,q i j} : Set R3) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hn _ _
  filter_upwards [hn 0 0,hp,hq] with x hz h1 h2
  exact ⟨fun h => hz (h.symm ▸ Submodule.zero_mem _),h1,h2⟩

/-- Almost every point of a compact polytope containing the origin belongs to a simplex from a
flag of the polytope. -/
theorem poly_cover {ι : Type} [Fintype ι] {u : ι → R3} {b : ι → ℝ}
    (hc : IsCompact (poly u b)) (hz : (0:R3) ∈ poly u b) :
    ∀ᵐ x ∂ν, x ∈ poly u b → ∃ v ∈ flags u b, x ∈ flagSimplex v.1 v.2.1 v.2.2 := by
  let S := fun i => sectionAt (poly u b) (u i) (b i)
  let T := fun i j => sectionAt (S i) (u j) (b j)
  let p := fun i => nearFace (S i)
  let q := fun i j => nearFace (T i j)
  have hS (i) : IsCompact (S i) := sectionAt_compact hc _ _
  have cS (i) : Convex ℝ (S i) := sectionAt_convex (poly_convex _ _) _ _
  filter_upwards [skip_stops p q] with x he
  intro hx
  obtain ⟨i,y,a,hy,hb,hi,ha,ha1,ex⟩ := poly_ray hc hz hx he.1
  rw [inner_zero_left] at hb
  rw [smul_zero,zero_add] at ex
  obtain ⟨hp,mp⟩ := nearFace_spec (hS i) (cS i) (show y ∈ S i from ⟨hy,hi⟩)
  have hpy : y ≠ p i := by
    intro h
    exact he.2.1 i (Submodule.mem_span_pair.mpr ⟨a,0,by rw [zero_smul,add_zero,ex,h]⟩)
  obtain ⟨j,z,c,hz',hj,hj',hc',hc1,ey⟩ := poly_ray hc hp.1 hy hpy
  have hzi : ⟪z,u i⟫ = b i := ray_tight hc' ey hp.2 hi
  have hT : IsCompact (T i j) := sectionAt_compact (hS i) _ _
  have cT : Convex ℝ (T i j) := sectionAt_convex (cS i) _ _
  obtain ⟨hq,mq⟩ := nearFace_spec hT cT (show z ∈ T i j from ⟨⟨hz',hzi⟩,hj'⟩)
  have hqz : z ≠ q i j := by
    intro h
    apply he.2.2 i j
    refine Submodule.mem_span_pair.mpr ⟨a*(1-c),a*c,?_⟩
    rw [ex,ey,h,smul_add,smul_smul,smul_smul]
  obtain ⟨k,r,d,hr,hk,hk',hd,hd1,ez⟩ := poly_ray hc hq.1.1 hz' hqz
  have hri : ⟪r,u i⟫ = b i := ray_tight hd ez hq.1.2 hzi
  have hrj : ⟪r,u j⟫ = b j := ray_tight hd ez hq.2 hj'
  have hf : Flag u b (p i) (q i j) r i j k :=
    ⟨hp.1,hq.1.1,hr,hb,hj,hk,hp.2,hq.1.2,hri,hq.2,hrj,hk',
      fun _ hu he => mp _ ⟨hu,he⟩,fun _ hu hi hj => mq _ ⟨⟨hu,hi⟩,hj⟩⟩
  refine ⟨(p i,q i j,r),⟨i,j,k,hf⟩, a*(1-c),a*(c*(1-d)),a*(c*d),
    mul_nonneg ha.le (sub_nonneg.mpr hc1),
    mul_nonneg ha.le (mul_nonneg hc'.le (sub_nonneg.mpr hd1)),
    mul_nonneg ha.le (mul_nonneg hc'.le hd.le),?_,?_⟩
  · linarith only [ha1]
  rw [ex,ey,ez]
  simp only [smul_add,smul_smul,add_assoc,p,q]

end YongLi
