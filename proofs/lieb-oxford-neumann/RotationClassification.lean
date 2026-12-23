module
-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeightedAntipodal
public import HeatAntipodal

@[expose] public section

/-!
# Classification of minimizers for a prescribed difference

The companion two-plate theorem gives the necessary positions. Use the empty
family of shells for unit weight, point plates for the two values, and the
positive normalization factor to compare the two Dirichlet integrals.
-/

noncomputable section
namespace Neumann

open Metric Set MeasureTheory Weighted
open scoped InnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {b B s : ℝ} {v w e : V} {f : V → ℝ}

private def unitShells : Shells Empty := ⟨fun _ => 0, fun _ => 1, by simp, by simp⟩

private theorem normalized_plate_energy (B : ℝ) (f : V → ℝ) :
    dirichlet B f = 3 / (4 * Real.pi) * energy (unitShells.domain B 3).w f := by
  unfold dirichlet energy
  congr 1
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with x
  change _ = (ball 0 B).indicator unitShells.weight x * _
  by_cases hx : x ∈ ball (0 : V) B <;> simp [hx, Shells.weight, Shells.V]

private theorem point_plate_lower (hbB : b ≤ B) (hs : 0 < s)
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hm : dirichlet B f ≤ gapMinimum b B s) :
    ENNReal.ofReal (energy (unitShells.domain B 3).w f) ≤
      plateValue (unitShells.domain B 3) 0 0 s v w := by
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  obtain ⟨U, hU, he, hE⟩ := extend_closed_pole hu.1
  have hp := mem_closedBall_zero_iff.mpr (hv.trans hbB)
  have hq := mem_closedBall_zero_iff.mpr (hw.trans hbB)
  have hd : s ≤ U v - U w := by
    rw [← he hp, ← he hq, hu.2.1 _ hp (by simp), hu.2.2 _ hq (by simp), sub_zero]
  have h : dirichlet B f ≤ dirichlet B u :=
    hm.trans ((gapMinimum_le hs hv hw hU hd).trans_eq hE)
  rw [normalized_plate_energy, normalized_plate_energy B u] at h
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left h (by positivity))

/-- Necessity of a diameter for an arbitrary minimizing triple. -/
theorem minimizing_pair_antipodal (hbB : b < B) (hs : 0 < s)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hd : f v - f w = s) (hm : dirichlet B f ≤ gapMinimum b B s) :
    ‖v‖ = b ∧ w = -v := by
  let u := fun x => f x - f w
  have hu : PlateAdmissible B 0 0 s v w u := by
    refine ⟨LipschitzOnWith.of_dist_le_mul ?_, ?_, ?_⟩
    · intro x hx y hy
      simpa only [u, dist_sub_right] using hf.dist_le_mul x hx y hy
    · intro x _ hx
      rw [sub_eq_zero.mp (norm_le_zero_iff.mp hx)]
      exact hd
    · intro x _ hx
      rw [sub_eq_zero.mp (norm_le_zero_iff.mp hx)]
      exact sub_self _
  let e := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he : ‖e‖ = 1 := by simp [e]
  have hb : 0 ≤ b := (norm_nonneg v).trans hv
  have hp : ‖b • e‖ ≤ b := by simp [norm_smul, he, abs_of_nonneg hb]
  have hq : ‖(-b) • e‖ ≤ b := by simp [norm_smul, he, abs_of_nonneg hb]
  have h := plate_le_trial (D := unitShells.domain B 3) hu
  exact unitShells.plate_minimizer_antipodal (by decide) hbB (by simp) le_rfl le_rfl hs he hv hw
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    (h.trans (point_plate_lower hbB.le hs hp hq ((shift_energy B f (f w)).trans_le hm)))

private theorem rotate_pole_energy {g : V → ℝ} (hg : LipschitzWith 1 g)
    (T : V ≃ₗᵢ[ℝ] V) (c : ℝ) (h : ∀ x ∈ closedBall (0 : V) B, f x = g (T x) + c) :
    dirichlet B f = dirichlet B g := by
  have he : EqOn (fun x => f x - c) (g ∘ T) (closedBall 0 B) :=
    fun x hx => sub_eq_of_eq_add (h x hx)
  rw [← shift_energy B f c, ← dirichlet_isometry hg T B, normalized_plate_energy,
    normalized_plate_energy B (g ∘ T), (unitShells.domain B 3).energy_eq_of_eqOn he]

private theorem align_minimizer {g : V → ℝ}
    (huniq : ∀ u : V → ℝ, LipschitzOnWith 1 u (closedBall 0 B) →
      u (b • e) = s → u ((-b) • e) = 0 → dirichlet B u ≤ dirichlet B g →
        EqOn g u (closedBall 0 B))
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) (hv : ‖v‖ ≤ B)
    (hd : f v - f w = s) (hvw : w = -v) (hE : dirichlet B f ≤ dirichlet B g)
    (T : V ≃ₗᵢ[ℝ] V) (hT : T v = b • e) :
    ∀ x ∈ closedBall (0 : V) B, f x = g (T x) + f w := by
  have hw : ‖w‖ ≤ B := by simpa [hvw] using hv
  obtain ⟨F, hF, hFf, hFE⟩ := extend_closed_pole hf
  have hTv : T.symm (b • e) = v := by rw [← hT, T.symm_apply_apply]
  have hTw : T.symm ((-b) • e) = w := by rw [neg_smul, map_neg, hTv, hvw]
  let U := fun x => (F ∘ T.symm) x - F w
  have hU : LipschitzWith 1 U := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [U, dist_sub_right, Function.comp_apply, T.symm.isometry.dist_eq] using
      hF.dist_le_mul (T.symm x) (T.symm y)
  have hp' : U (b • e) = s := by
    rw [hFf (mem_closedBall_zero_iff.mpr hv), hFf (mem_closedBall_zero_iff.mpr hw)] at hd
    simpa only [U, Function.comp_apply, hTv] using hd
  have hq' : U ((-b) • e) = 0 := by simp only [U, Function.comp_apply, hTw, sub_self]
  have heq := huniq U hU.lipschitzOnWith hp' hq' (by
    unfold U
    rw [shift_energy, dirichlet_isometry hF, hFE]
    exact hE)
  intro x hx
  have hTx : T x ∈ closedBall (0 : V) B := by simpa using hx
  rw [heq hTx, hFf hx, hFf (mem_closedBall_zero_iff.mpr hw)]
  simp [U]

/-- A single function on a fixed diameter represents every minimizing triple,
and the formula holds for every orthogonal map taking the high point to its pole. -/
theorem minimizer_classification (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2 * b)
    (he : ‖e‖ = 1) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g = gapMinimum b B s ∧
      ∀ (f : V → ℝ) (v w : V), LipschitzOnWith 1 f (closedBall 0 B) →
        ‖v‖ ≤ b → ‖w‖ ≤ b → f v - f w = s →
        (dirichlet B f = gapMinimum b B s ↔
          ‖v‖ = b ∧ w = -v ∧ ∀ T : V ≃ₗᵢ[ℝ] V, T v = b • e →
            ∀ x ∈ closedBall (0 : V) B, f x = g (T x) + f w) := by
  have hb : 0 < b := by linarith
  obtain ⟨g, hg, hr, hp, hq, hm⟩ := fixed_poles_solution hb hbB hs hsb he
  obtain ⟨u, hu, _, hd, huE⟩ := heat_realizesMinimum hb hbB hs hsb he
  have h₁ := (hm (fun x => u x - u ((-b) • e))
    (LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
      simpa only [dist_sub_right] using hu.dist_le_mul x y) hd (sub_self _)).1
  rw [shift_energy, huE] at h₁
  obtain ⟨hn, hn'⟩ := pole_norm hb he
  have hE := h₁.antisymm (gapMinimum_le hs hn.le hn'.le hg (by rw [hp, hq, sub_zero]))
  refine ⟨g, hg, hr, hp, hq, hE, ?_⟩
  intro f v w hf hv hw hδ
  constructor
  · intro h
    obtain ⟨hv', hw'⟩ := minimizing_pair_antipodal hbB hs hf hv hw hδ h.le
    refine ⟨hv', hw', ?_⟩
    intro T hT
    exact align_minimizer (fun u h₁ h₂ h₃ => (hm u h₁ h₂ h₃).2) hf (hv.trans hbB.le)
      hδ hw' (h.trans hE.symm).le T hT
  · rintro ⟨hv', _, hform⟩
    let T := (Submodule.span ℝ {v - b • e})ᗮ.reflection
    have hT : T v = b • e := Submodule.reflection_sub (hv'.trans hn.symm)
    exact (rotate_pole_energy hg T (f w) (hform T hT)).trans hE

/-- Isometries fixing the pole direction preserve the normalized minimizer.
Those reversing the direction, including equatorial reflection, complement its values. -/
theorem pole_symmetries (hb : 0 < b) (hbB : b < B) (he : ‖e‖ = 1)
    (hs : 0 < s) (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (hp : f (b • e) = s) (hq : f ((-b) • e) = 0)
    (hm : dirichlet B f = gapMinimum b B s) (T : V ≃ₗᵢ[ℝ] V) :
    (T e = e → ∀ x ∈ closedBall (0 : V) B, f (T x) = f x) ∧
    (T e = -e → ∀ x ∈ closedBall (0 : V) B, f (T x) = s - f x) := by
  obtain ⟨hn, hn'⟩ := pole_norm hb he
  obtain ⟨g, hg, heq, hE⟩ := extend_closed_pole hf
  rw [heq (mem_closedBall_zero_iff.mpr (hn.trans_le hbB.le))] at hp
  rw [heq (mem_closedBall_zero_iff.mpr (hn'.trans_le hbB.le))] at hq
  rw [← hE] at hm
  have hmin (u : V → ℝ) (hu : LipschitzWith 1 u) (hp' : u (b • e) = g (b • e))
      (hq' : u ((-b) • e) = g ((-b) • e)) : dirichlet B g ≤ dirichlet B u := by
    rw [hm]
    exact gapMinimum_le hs hn.le hn'.le hu (by rw [hp', hq', hp, hq, sub_zero])
  have huniq (u : V → ℝ) (hu : LipschitzWith 1 u) (hp' : g (b • e) = u (b • e))
      (hq' : g ((-b) • e) = u ((-b) • e)) (hE : dirichlet B u ≤ dirichlet B g) :
      EqOn g u (closedBall 0 B) :=
    fixed_poles_unique (hb.trans hbB) (hn'.trans_lt hbB) hg hu hp' hq' hmin hE
  have hT : LipschitzWith 1 (g ∘ T) := by simpa using hg.comp T.lipschitzWith
  have hTx (x) (hx : x ∈ closedBall (0 : V) B) : T x ∈ closedBall (0 : V) B := by simpa using hx
  constructor
  · intro h x hx
    rw [heq (hTx x hx), heq hx]
    exact (huniq (g ∘ T) hT (by simp [h]) (by simp [h]) (dirichlet_isometry hg T B).le hx).symm
  · intro h x hx
    rw [heq (hTx x hx), heq hx]
    let φ := fun t : ℝ => s - t
    have hφ : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun a b => by
      simp only [φ, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left, abs_sub_comm,
        le_refl]
    have hU : LipschitzWith 1 (φ ∘ (g ∘ T)) := by simpa using hφ.comp hT
    have hle := (range_contraction B hT hφ).trans_eq (dirichlet_isometry hg T B)
    rw [neg_smul] at hq
    have hEq := huniq _ hU (by simp [φ, h, hp, hq]) (by simp [φ, h, hp, hq]) hle hx
    change g x = s - g (T x) at hEq
    linarith only [hEq]

end Neumann
