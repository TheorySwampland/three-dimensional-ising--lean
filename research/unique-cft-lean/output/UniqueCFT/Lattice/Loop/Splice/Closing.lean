module

public import UniqueCFT.Lattice.Loop.Splice.Cut
public import UniqueCFT.Lattice.Collar.Levels
public import UniqueCFT.Lattice.Loop.ContactPortionOpen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Under a short radial contraction the clipped transverse
coordinate has an explicit one-sided error. The high level recedes
fast enough to absorb that error on the negative side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Curve Geometry.Collar.Band

variable {r a ρ σ k : ℝ} {i j : Bool} {z : ℂ}

theorem line_bounds (hr : 0 < r) (hk : k ∈ Ioo (0:ℝ) 1) (z : ℂ) :
    k * line r z ≤ line r (k • z) ∧
    line r (k • z) ≤ k * line r z + 2*r*(1-k) := by
  have hp := mul_pos hr (sub_pos.mpr hk.2)
  simp only [line,Complex.smul_re,Complex.smul_im,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos hk.1,mul_min_of_nonneg _ _ hk.1.le]
  rw [← min_add_add_right]
  exact ⟨min_le_min le_rfl (by linarith only [hp]),min_le_min
    (by linarith only [hp]) (by linarith only)⟩

theorem line_exact (hr : 0 < r) (hk : k ∈ Ioo (0:ℝ) 1)
    (hx : line r z = min z.re z.im) :
    line r (k • z) = k * line r z := by
  refine le_antisymm ?_ (line_bounds hr hk _).1
  rw [hx,mul_min_of_nonneg _ _ hk.1.le,line,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,smul_eq_mul]
  exact min_le_left _ _

theorem high_recedes (hr : 0 < r) (ha : 0 < a) (hρ : ρ ∈ levels a)
    (hσ : σ ∈ levels a) (hlt : ρ < σ) :
    highCut a σ < ((r+ρ)/(r+σ))*highCut a ρ - 2*r*(1-(r+ρ)/(r+σ)) := by
  have hd := add_pos hr (ha.trans_le hσ.1)
  have hm : 0 < 2*ρ+2*σ-11*a/3 := by linarith only [ha,hρ.1,hσ.1]
  unfold highCut
  field_simp
  linarith only [mul_pos (sub_pos.mpr hlt) hm]

theorem across_high (hr : 0 < r) (ha : 0 < a) (hρ : ρ ∈ levels a)
    (hσ : σ ∈ levels a) (hlt : ρ < σ)
    (hx : highCut a ρ ≤ orient i (line r z)) :
    highCut a σ < orient i (line r (((r+ρ)/(r+σ)) • z)) := by
  let k := (r+ρ)/(r+σ)
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨div_pos (add_pos hr (ha.trans_le hρ.1))
    (add_pos hr (ha.trans_le hσ.1)),(div_lt_one (add_pos hr (ha.trans_le hσ.1))).mpr
      (add_lt_add_right hlt _)⟩
  cases i
  · exact ((levels_order hr ha hρ hσ hlt).2.trans_le
      (mul_le_mul_of_nonneg_left hx hk.1.le)).trans_le (line_bounds hr hk z).1
  change highCut a ρ ≤ -line r z at hx
  change highCut a σ < -line r (k • z)
  have hh : highCut a σ < k*highCut a ρ - 2*r*(1-k) := high_recedes hr ha hρ hσ hlt
  linarith only [hh,(line_bounds hr hk z).2,mul_le_mul_of_nonneg_left hx hk.1.le]

theorem station_inside (hρ : 0 < ρ) (hr : ρ < r) (hk : k ∈ Ioo (0:ℝ) 1)
    (he : r-σ < k*(r-ρ)) (hz : z ∈ closure (pad r ρ j)) : k • z ∈ pad r σ j := by
  have hd := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  have hw := mul_le_mul_of_nonneg_left hd hk.1.le
  rw [dist_eq_norm] at hw
  have ha : k • station r ρ j - station r σ j =
      station (k*(r-ρ)-(r-σ)) 0 j := by
    cases j <;> apply Complex.ext <;>
      simp only [station,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
        smul_eq_mul,Bool.false_eq_true,ite_true,ite_false] <;> ring
  have hb : ‖station (k*(r-ρ)-(r-σ)) 0 j‖ = k*(r-ρ)-(r-σ) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr he.le)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    cases j <;> simp [station,pow_two]
  have hf := dist_triangle (k • z) (k • station r ρ j) (station r σ j)
  rw [dist_eq_norm (k • z) (k • station r ρ j),← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hk.1,dist_eq_norm (k • station r ρ j),ha,hb] at hf
  exact mem_ball.mpr (by linarith only [hf,hw,mul_lt_of_lt_one_left (hρ.trans hr) hk.2])

end UniqueCFT.Entropy.Sweep.Splice
end
