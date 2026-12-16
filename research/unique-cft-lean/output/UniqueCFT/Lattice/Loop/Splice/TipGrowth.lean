module

public import UniqueCFT.Lattice.Loop.Splice.Tip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The circular tips are radial after adding the support disk. Any
point on a missing seam of the union lies in its closure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart

namespace Guard

variable {g : Bend} {r b k : ℝ} {z : ℂ} {i : Bool} (h : Guard g r b)
include h

theorem cap_dilate (hk : k ∈ Ioo (0:ℝ) 1) (hz : z ∈ closure (cap r g.T)) :
    k • z ∈ cap r g.T := by
  have hu : dist (z+pole r) (pole g.T) ≤ g.T :=
    closure_minimal (show cap r g.T ⊆ {x : ℂ | dist (x+pole r) (pole g.T) ≤ g.T} from
      fun _ hx => (show dist _ _ < _ from hx).le)
      (isClosed_le (by fun_prop) continuous_const) hz
  have hv : ‖pole r - pole g.T‖ < g.T := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    simp only [Complex.sub_re,Complex.sub_im,pole,sub_zero,abs_zero,zero_add]
    rw [abs_of_nonneg (by linarith only [h.reserve.le,g.total] : 0 ≤ -r - -g.T)]
    linarith only [h.reserve.pos]
  change dist _ _ < _
  rw [dist_eq_norm] at hu ⊢
  rw [show k • z + pole r - pole g.T =
    k • (z + pole r - pole g.T) + (1-k) • (pole r - pole g.T) by
      rw [sub_smul,one_smul,smul_sub,smul_add,smul_sub]; abel]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hk.1,abs_of_pos (sub_pos.mpr hk.2)]
  linarith only [mul_le_mul_of_nonneg_left hu hk.1.le,
    mul_lt_mul_of_pos_left hv (sub_pos.mpr hk.2)]

theorem tip_dilate (hk : k ∈ Ioo (0:ℝ) 1) (hz : z ∈ closure (tip g r i)) :
    k • z ∈ ball (0:ℂ) r ∪ tip g r i := by
  have ho := continuous_orient_re i
  have hx : orient i z.re ∈ Icc 0 (g.d/8) := by
    apply closure_minimal _ (isClosed_Icc.preimage ho) hz
    intro v hv
    exact ⟨hv.1.le,hv.2.1.le⟩
  have hy : r/2 ≤ z.im :=
    closure_minimal (show tip g r i ⊆ {v : ℂ | r/2 ≤ v.im} from fun _ hv => hv.2.2.1.le)
      (isClosed_le continuous_const Complex.continuous_im) hz
  have hu : z.im ≤ r :=
    closure_minimal (show tip g r i ⊆ {v : ℂ | v.im ≤ r} from
      fun _ hv => (tip_bounds hv).2.2.le) (isClosed_le Complex.continuous_im continuous_const) hz
  have hl : |(k • z).re| = k * orient i z.re := by
    rw [Complex.smul_re,smul_eq_mul,abs_mul,abs_of_pos hk.1,
      ←abs_orient i z.re,abs_of_nonneg hx.1]
  have hr := (half_pos h.reserve.pos).trans_le hy
  have ht := Complex.norm_le_abs_re_add_abs_im (k • z)
  rw [hl,Complex.smul_im,smul_eq_mul,abs_of_pos (mul_pos hk.1 hr)] at ht
  have ha := (mul_le_of_le_one_left hx.1 hk.2.le).trans hx.2
  apply or_iff_not_imp_left.mpr
  intro hn
  rw [mem_ball,dist_zero_right,not_lt] at hn
  have hm : 0 < orient i z.re := by
    by_contra! he
    have h₁ := (mul_lt_of_lt_one_left hr hk.2).trans_le hu
    linarith only [ht,hn,h₁,mul_nonpos_of_nonneg_of_nonpos hk.1.le he]
  have hq : orient i (k • z).re = k * orient i z.re := by
    rw [Complex.smul_re,smul_eq_mul]
    cases i <;> simp [orient]
  refine ⟨hq.symm ▸ mul_pos hk.1 hm,?_,?_,h.cap_dilate hk (closure_mono
    (show tip g r i ⊆ cap r g.T from fun _ hv => hv.2.2.2) hz)⟩
  · rw [hq]
    exact (mul_lt_of_lt_one_left hm hk.2).trans_le hx.2
  rw [Complex.smul_im,smul_eq_mul]
  linarith only [ht,hn,ha,h.thickness,h.reserve.pos]

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
