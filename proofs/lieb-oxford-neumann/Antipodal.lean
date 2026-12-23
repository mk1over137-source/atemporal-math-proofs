module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PoleReduction

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

variable {f g : V → ℝ}

variable {e : V}

/-- Extend a local competitor without changing its energy on the open ball. -/
theorem extend_closed_pole (hf : LipschitzOnWith 1 f (closedBall 0 B)) :
    ∃ g, LipschitzWith 1 g ∧ EqOn f g (closedBall 0 B) ∧ dirichlet B g = dirichlet B f := by
  obtain ⟨g,hg,he⟩ := hf.extend_real
  refine ⟨g,hg,he,?_⟩
  unfold dirichlet
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using he (ball_subset_closedBall hy)
  dsimp
  rw [h.fderiv_eq]

/-- Both prescribed poles lie on the same sphere. -/
theorem pole_norm (hb : 0 < b) (he : ‖e‖ = 1) :
    ‖b • e‖ = b ∧ ‖(-b) • e‖ = b := by
  simp [norm_smul,he,Real.norm_of_nonneg hb.le]

/-- The comparison in Theorem 9, with only a local Lipschitz constraint.
The Sobolev and first-variation hypotheses are needed only below diameter. -/
theorem antipodal_closed (hb : 0 < b) (hbB : b < B) (hs : 0 < s)
    (he : ‖e‖ = 1) (H : s < 2 * b → poleHypotheses b B s e)
    (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : f v - f w = s) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g ≤ dirichlet B f := by
  obtain ⟨F,hF,hfF,hE⟩ := extend_closed_pole hf
  rw [hfF (mem_closedBall_zero_iff.mpr (hv.trans hbB.le)),
    hfF (mem_closedBall_zero_iff.mpr (hw.trans hbB.le))] at hd
  rw [← hE]
  by_cases h : s < 2 * b
  · exact antipodal_reduction hb hbB hs he (H h) hF hv hw hd
  have hle : s ≤ 2 * b := by
    have hdist : |F v - F w| ≤ ‖v-w‖ := by
      simpa [Real.dist_eq,dist_eq_norm] using hF.dist_le_mul v w
    linarith [(abs_le.mp hdist).2,norm_sub_le v w]
  have heq := hle.antisymm (not_lt.mp h)
  obtain ⟨u,hu,_,hu₁,hu₂,huE⟩ := diameter_reduction hb he hF hv hw (hd.trans heq) B
  obtain ⟨g,⟨hg,hr,hp,hm⟩,hgE⟩ := pole_clip (v := b • e) (w := (-b) • e)
    (s := s) (δ := 0) B hu (by linarith) (by linarith)
  rw [sub_zero] at hr hp
  exact ⟨g,hg,hr,hp _ (mem_closedBall_self le_rfl),hm _ (mem_closedBall_self le_rfl),
    hgE.trans_eq huE⟩

/-- No elliptic input is needed for existence and uniqueness with the two
locations and values fixed. Equality is on the closed outer ball. -/
theorem fixed_poles_solution (hb : 0 < b) (hbB : b < B) (hs : 0 < s)
    (hsb : s ≤ 2 * b) (he : ‖e‖ = 1) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧
      ∀ u : V → ℝ, LipschitzOnWith 1 u (closedBall 0 B) → u (b • e) = s → u ((-b) • e) = 0 →
        dirichlet B g ≤ dirichlet B u ∧
        (dirichlet B u ≤ dirichlet B g → EqOn g u (closedBall 0 B)) := by
  let p := b • e
  let q := (-b) • e
  let S : Set ℝ := {a | ∃ u : V → ℝ, LipschitzWith 1 u ∧ u p = s ∧ u q = 0 ∧ a = dirichlet B u}
  have hc {u : V → ℝ} (hl : LipschitzWith 1 u) (hd : s ≤ u p - u q) :
      ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
        g p = s ∧ g q = 0 ∧ dirichlet B g ≤ dirichlet B u := by
    obtain ⟨g,⟨hg,hr,hp,hm⟩,hgE⟩ := pole_clip (δ := 0) B hl hd (by linarith)
    rw [sub_zero] at hr hp
    exact ⟨g,hg,hr,hp _ (mem_closedBall_self le_rfl),hm _ (mem_closedBall_self le_rfl),hgE⟩
  have hn : S.Nonempty := by
    have hu : LipschitzWith 1 (fun x => dist x q) := LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_dist_sub_le x y q
    have hd : dist p q = 2 * b := by
      rw [dist_eq_norm,show p-q = (2 * b) • e by unfold p q; module,
        norm_smul,he,mul_one,Real.norm_of_nonneg (by positivity)]
    obtain ⟨g,hg,_,hp,hq,_⟩ := hc hu (by simpa [hd] using hsb)
    exact ⟨_,g,hg,hp,hq,rfl⟩
  have hm : ∀ u : V → ℝ, LipschitzWith 1 u → u p = s → u q = 0 → sInf S ≤ dirichlet B u := by
    intro u hu hp hq
    refine csInf_le ?_ (show dirichlet B u ∈ S from ⟨u,hu,hp,hq,rfl⟩)
    refine ⟨0,?_⟩
    rintro _ ⟨u,_,_,_,rfl⟩
    exact dirichlet_nonneg _ _
  obtain ⟨g,hg,hr,hp,hq,hE⟩ := pole_limit (B := B) (v := p) (w := q) (s := s) (A := sInf S) (by
    intro ε hε
    obtain ⟨_,⟨u,hu,hp,hq,rfl⟩,hle⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hε)
    obtain ⟨g,hg,hr,hgp,hgq,hgE⟩ := hc hu (by rw [hp,hq,sub_zero])
    exact ⟨g,hg,hr,by simp [hgp,hε.le],by simp [hgq,hε.le],hgE.trans hle.le⟩)
  have hnp : ‖p‖ = b := (pole_norm hb he).1
  have hnq : ‖q‖ = b := (pole_norm hb he).2
  refine ⟨g,hg,hr,hp,hq,?_⟩
  intro u hu hup huq
  obtain ⟨F,hF,hfF,hFE⟩ := extend_closed_pole hu
  have hFp : F p = s := (hfF (mem_closedBall_zero_iff.mpr (hnp.le.trans hbB.le))).symm.trans hup
  have hFq : F q = 0 := (hfF (mem_closedBall_zero_iff.mpr (hnq.le.trans hbB.le))).symm.trans huq
  refine ⟨(hE.trans (hm F hF hFp hFq)).trans_eq hFE,fun heq => ?_⟩
  refine (fixed_poles_unique (hb.trans hbB) (hnq.trans_lt hbB) hg hF (hp.trans hFp.symm)
    (hq.trans hFq.symm) ?_ (hFE.trans_le heq)).trans hfF.symm
  exact fun z hz hzp hzq => hE.trans (hm z hz (hzp.trans hp) (hzq.trans hq))


theorem antipodal_realizesMinimum (hb : 0 < b) (hbB : b < B)
    (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1)
    (H : s < 2 * b → poleHypotheses b B s e) :
    realizesMinimum b B s (b • e) ((-b) • e) := by
  obtain ⟨f,v,w,hf,_,hv,hw,hd,hmin⟩ := gapMinimum_mem (hb.trans hbB) hs hsb
  obtain ⟨g,hg,_,hp,hq,hgE⟩ := antipodal_closed hb hbB hs he H hf.lipschitzOnWith hv hw hd
  have hgap : g (b • e) - g ((-b) • e) = s := by rw [hp,hq,sub_zero]
  refine ⟨fun x => g x - g 0, LipschitzWith.of_dist_le_mul (fun x y => by
    simpa only [dist_sub_right] using hg.dist_le_mul x y), sub_self _,
    by rw [sub_sub_sub_cancel_right,hgap], ?_⟩
  rw [shift_energy]
  exact (hgE.trans_eq hmin.symm).antisymm (gapMinimum_le hs (pole_norm hb he).1.le
    (pole_norm hb he).2.le hg hgap.ge)

theorem antipodal_pinned_limit (hb : 0 < b) (hbB : b < B)
    (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1)
    (H : s < 2 * b → poleHypotheses b B s e) (D : ∀ n, FiniteData b B n) :
    Tendsto (fun n => s^3 / sInf (pinnedCosts (D n) (b • e) ((-b) • e) s))
      atTop (𝓝 (gapEnvelope b B s)) :=
  pinned_limit hb hbB hs hsb (pole_norm hb he).1.le (pole_norm hb he).2.le
    (antipodal_realizesMinimum hb hbB hs hsb he H) D

end Neumann
