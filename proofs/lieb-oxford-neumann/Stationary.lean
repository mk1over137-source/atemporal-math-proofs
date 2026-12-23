module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import Quadratic

@[expose] public section

/-!
# The optimized comparison at a gap realized by the conical trial

On the branch 2+Qh > 0 the square root in the optimized comparison is
exactly (2+Qh)/2. Its scale z therefore satisfies zd/4 = h. This proof
includes Q = 0 and does not divide by Q.
-/
noncomputable section
namespace Neumann

theorem stationary_scale {Q d h : ℝ} (he : gap Q h = d) (hq : 0 < 2 + Q*h) :
    optScale 1 Q d = 4 / (4 + Q*h) := by
  have hs : 1 + Q*d/(4*1) = ((2 + Q*h)/2)^2 := by rw [← he, gap]; ring
  unfold optScale
  rw [hs, Real.sqrt_sq (by positivity), show 1 + (2+Q*h)/2 = (4+Q*h)/2 by ring]
  rw [div_div_eq_mul_div, show (2:ℝ)*2 = 4 by norm_num]

theorem stationary_majorant {b B d h : ℝ} (hb : 0 < b) (hbB : b < B)
    (hd : 0 < d) (hdB : d < 4*(B-b)) (hdb : d ≤ 2*b)
    (hne : (gapRatios b B d).Nonempty) (hh : 0 < h)
    (he : gap (offset B b) h = d) (hq : 0 < 2 + offset B b*h) :
    gapEnvelope b B d ≤ (4 + offset B b*h)^3 / (8 + 3*offset B b*h) := by
  let Q := offset B b
  have hl := offset_gap_lower hb hbB hd (L := 1) (by rw [mul_one]; exact hdb)
  have hu := gap_optimized_factor hb hbB hd hdB hdb hne
  rw [← optimized_factor_eq hd hl, stationary_scale he hq] at hu
  have h4 : 0 < 4 + Q*h := by
    apply pos_of_mul_pos_right _ hh.le
    rw [show h*(4+Q*h) = gap Q h by unfold gap; ring, he]
    exact hd
  have h8 : 0 < 8 + 3*Q*h := by change 0 < 2 + Q*h at hq; linarith
  have hid : 16*1 / ((4 / (4 + Q*h))^2 * (3 - 4 / (4 + Q*h))) =
      (4 + Q*h)^3 / (8 + 3*Q*h) := by
    rw [show 3 - 4 / (4 + Q*h) = (8 + 3*Q*h)/(4 + Q*h) by field_simp; ring]
    field_simp
    norm_num
  rw [hid, div_le_div_iff_of_pos_right (sq_pos_of_pos hd)] at hu
  exact (sub_le_sub_iff_left _).mp hu

end Neumann
