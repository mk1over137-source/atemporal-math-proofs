module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PatchCost

@[expose] public section

/-!
# Removing the cutoff loss in the antipodal trial

Choose r = 1+t and L = 1/t with t positive and small. These parameters
are fixed before the core radius tends to zero, so the local estimates
need no uniformity in r and L.
-/

open Set Metric Filter
open scoped Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {b B ε : ℝ}

private theorem patch_parameters (a : ℝ) (hε : 0 < ε) :
    ∃ r L : ℝ, 1 < r ∧ r < L ∧
      6*(r^3*L^3/(L^3-r^3))*a^2 + ε/2 ≤ 6*a^2 + ε := by
  let F := fun t : ℝ => 6*((1+t)^3/(1-(1+t)^3*t^3))*a^2 + ε/2
  have hc : ContinuousAt F 0 := by
    unfold F
    fun_prop (disch := norm_num)
  have he : F 0 < 6*a^2 + ε := by
    norm_num [F]
    linarith
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (1+t)*t < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), F t < 6*a^2 + ε :=
    hc.tendsto.eventually (Iio_mem_nhds he)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hlt,hcost⟩ := (hp.and
    (eventually_nhdsWithin_of_eventually_nhds (hnear.and hsmall))).exists
  refine ⟨1+t,1/t,lt_add_of_pos_right _ ht,(lt_div_iff₀ ht).mpr hlt,?_⟩
  have hid : (1/t)^3 - (1+t)^3 = (1-(1+t)^3*t^3)*(1/t)^3 := by
    field_simp
  rw [hid, mul_div_mul_right _ _ (by positivity : (1/t)^3 ≠ 0)]
  exact hcost.le

/-- For every positive tolerance, every sufficiently small radius admits
a one-Lipschitz trial with exact conical cores and the stated repair cost. -/
theorem sharp_patch (hb : 0 < b) (hbB : b < B) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ (v : V) (e : V → ℝ), ‖v‖ = b ∧
      (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |(trial B h v + e) x - (trial B h v + e) y| ≤ dist x y) ∧
      (∀ x, dist x v ≤ h → (trial B h v + e) x = trial B h v v - dist x v) ∧
      (∀ x, dist x (-v) ≤ h → (trial B h v + e) x = trial B h v (-v) + dist x (-v)) ∧
      dirichlet B e ≤ (6*(poleSlope B b)^2+ε)*h^7 := by
  let v := b • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hv : ‖v‖ = b := by simp [v, norm_smul, Real.norm_of_nonneg hb.le]
  obtain ⟨r,L,hr,hrL,hcost⟩ := patch_parameters (poleSlope B b) hε
  filter_upwards [dipolePatch_admissible hb hbB hr hrL hv,
    dipolePatch_cost hb hbB hv hr hrL (half_pos hε), self_mem_nhdsWithin] with h ha hd hh
  obtain ⟨_,_,hl,hp,hm⟩ := ha
  exact ⟨v,dipolePatch B h r L v,hv,hl,hp,hm,
    hd.trans (mul_le_mul_of_nonneg_right hcost (pow_nonneg (le_of_lt hh) 7))⟩

end Neumann
