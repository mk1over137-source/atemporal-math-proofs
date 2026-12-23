module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import CoulombLimit
public import Mean
public import GreenIdentity

@[expose] public section

/-!
## The Coulomb integral of the three-dimensional smear by reciprocity

Compare the same two centers at core radii h and k. Reflection interchanges
the two cross terms. The regular terms are independent of k, and harmonic
averaging evaluates them at the centers. Letting k tend to zero gives
the volume interpretation of the shell formula, even inside the core.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B h k : ℝ} {v w c : V}

private lemma smear_mean (hk : 0 < k)
    (hh : 0 < h) (hc : ‖c‖ < B) (hv : ‖v‖ + h < B) :
    avg h v (smearedPotential B k c) =
      avg h v (fun x => shellNewton k ‖x-c‖) + regKernel B v c := by
  obtain ⟨_,hl⟩ := smeared_lipschitz hk hc
  have hs : closedBall v h ⊆ closedBall 0 B := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith
  have hg : ContinuousOn (fun x => regKernel B x c) (closedBall v h) := by
    have hf := (hl.continuousOn.mono hs).sub (shellNewton_cont hk c).continuousOn
    change ContinuousOn (fun x => (shellNewton k ‖x-c‖ + regKernel B x c) - shellNewton k ‖x-c‖) (closedBall v h) at hf
    simpa only [add_sub_cancel_left] using hf
  rw [← avg_regKernel hh hc hv]
  exact avg_add (shellNewton_cont hk c).continuousOn hg

private lemma one_side (hk : 0 < k)
    (hkh : k ≤ h) (hv : ‖v‖ + h < B) (hw : ‖w‖ + h < B) :
    avg h v (dipole B k v w) =
      2/h - 2*k/(3*h^2) + regKernel B v v -
      (avg h v (fun x => shellNewton k ‖x-w‖) + regKernel B v w) := by
  have hh := hk.trans_le hkh
  have hv' : ‖v‖ < B := by linarith
  have hw' : ‖w‖ < B := by linarith
  obtain ⟨_,hl⟩ := smeared_lipschitz hk hv'
  obtain ⟨_,hr⟩ := smeared_lipschitz hk hw'
  have hs : closedBall v h ⊆ closedBall 0 B := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith
  unfold dipole
  rw [avg_sub (hl.continuousOn.mono hs) (hr.continuousOn.mono hs),
    smear_mean hk hh hv' hv, smear_mean hk hh hw' hv, avg_shellNewton hk hkh v]

private lemma limiting_identity (gr : ExactGreen)
    (hk : 0 < k) (hkh : k ≤ h) (hv : ‖v‖ + h < B) (hw : ‖w‖ + h < B) :
    avg k v (dipole B h v w) - avg k w (dipole B h v w) =
      4/h - 4*k/(3*h^2) + regularPair B v w -
      2 * avg h v (fun x => shellNewton k ‖x-w‖) := by
  have his := one_side hk hkh hw hv
  have hrs : avg h w (dipole B k w v) = -avg h w (dipole B k v w) := by
    unfold avg dipole
    simp_rw [show ∀ x, smearedPotential B k w x - smearedPotential B k v x =
      -(smearedPotential B k v x - smearedPotential B k w x) by intro x; ring,
      mul_neg, integral_neg, mul_neg]
  rw [hrs, shellNewton_exchange h k w v] at his
  rw [dipole_reciprocity gr hk hkh hv hw, one_side hk hkh hv hw, regularPair]
  rw [sub_eq_add_neg _ (avg h w (dipole B k v w)), his]
  ring

theorem shellNewton_of_green (gr : ExactGreen) (hh : 0 < h) (v w : V) :
    avg h v (fun x => ‖x-w‖⁻¹) = shellNewton h ‖v-w‖ := by
  let B := ‖v‖ + ‖w‖ + h + 1
  have hv : ‖v‖ + h < B := by unfold B; linarith [norm_nonneg w]
  have hw : ‖w‖ + h < B := by unfold B; linarith [norm_nonneg v]
  obtain ⟨_,hl⟩ := (gr hh hv hw).1
  have lhs := (avg_tendsto hh hv hl).sub (avg_tendsto hh hw hl)
  let q := fun k : ℝ => 4/h - 4*k/(3*h^2) + regularPair B v w
  have hq : Continuous q := by unfold q; fun_prop
  have rhs := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hq.tendsto 0)).sub
    ((shellNewton_limit h v w).const_mul 2)
  have hlim : dipole B h v w v - dipole B h v w w =
      q 0 - 2 * avg h v (fun x => ‖x-w‖⁻¹) := by
    apply tendsto_nhds_unique lhs
    refine rhs.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hh] with k hk
    exact (limiting_identity gr hk.1 hk.2 hv hw).symm
  have hz : shellNewton h 0 = 2/h := by
    rw [shellNewton_inside hh le_rfl hh.le]
    field_simp
    ring
  simp only [dipole, smearedPotential, sub_self, norm_zero, hz, norm_sub_rev w v,
    q, regularPair] at hlim
  linear_combination hlim / 2

/-- The Coulomb potential is the actual convolution against the three-dimensional
probability density, including when the pole lies inside the core. -/
theorem coulomb_shell (hh : 0 < h) (v y : V) :
    avg h v (fun x => ‖x-y‖⁻¹) = shellNewton h ‖v-y‖ :=
  shellNewton_of_green exact_green hh v y

/-- The explicit formula (2), now in ordinary Euclidean volume. -/
theorem coulomb_formula (hh : 0 < h) (v y : V) :
    (1 / (4*Real.pi)) * (∫ x, rho h v x * ‖x-y‖⁻¹) =
    if ‖y-v‖ ≤ h then (2*h-‖y-v‖)/h^2 else 1/‖y-v‖ := by
  change avg h v (fun x => ‖x-y‖⁻¹) = _
  rw [coulomb_shell hh, norm_sub_rev v y]
  split_ifs with h'
  · exact shellNewton_inside hh (norm_nonneg _) h'
  · exact shellNewton_outside hh (le_of_not_ge h')

/-- Newton self-interaction without a factor 1/2. -/
theorem coulomb_self (hh : 0 < h) (v : V) :
    avg h v (fun y => avg h v (fun x => ‖x-y‖⁻¹)) = 4/(3*h) := by
  simp_rw [coulomb_shell hh, norm_sub_rev v]
  rw [avg_shellNewton hh le_rfl]
  field_simp
  ring

/-- Actual mutual interaction of two disjoint spread charges. -/
theorem coulomb_cross (hh : 0 < h) (hk : 0 < k) (hd : h+k ≤ dist v w) :
    avg h v (fun y => avg k w (fun x => ‖x-y‖⁻¹)) = 1 / dist v w := by
  have hs : h < ‖v-w‖ := by rw [← dist_eq_norm]; linarith
  rw [one_div, dist_eq_norm, ← avg_inv_dist hh hs]
  apply avg_congr
  intro y hy
  have hsep : k ≤ ‖y-w‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_left v w y, mem_ball.mp hy]
  dsimp only
  rw [coulomb_shell hk, norm_sub_rev w y, shellNewton_outside hk hsep, one_div]

end Neumann
