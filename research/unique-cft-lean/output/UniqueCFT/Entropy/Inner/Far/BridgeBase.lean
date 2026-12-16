module

public import UniqueCFT.Entropy.Inner.Far.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common floor and intrinsic coordinates of a vertical cut.
All point inequalities include the cut itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Metric

def actual (N β b : ℝ) : Column :=
  ⟨N,β,b,(⟨N,β,b,fun _ => 0⟩ : Column).floorCurve⟩

theorem actual_floor (N β b : ℝ) : (actual N β b).φ = (actual N β b).floorCurve := rfl

variable {N β b r : ℝ} {g : Column} {i j : Bool} {z w : ℂ}

theorem actual_valid (hN : 0 < N) (hβ : β ∈ Ioc 0 (1/1000000:ℝ)) (hb : b ∈ Ioc 0 (β/4)) :
    (actual N β b).Valid := by
  refine ⟨hN,hβ,hb,?_,?_⟩
  · rw [actual_floor]
    unfold floorCurve
    fun_prop
  · intro x
    rw [actual_floor,floorCurve]
    refine ⟨le_min ?_ ?_,min_le_left _ _⟩
    · exact div_nonneg hN.le (by norm_num)
    · exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hN.le)

theorem u_dist (g : Column) (i : Bool) (z w : ℂ) :
    |g.u i z - g.u i w| ≤ dist z w := by
  rw [u,u]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm,dist_eq_norm,← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem v_dist (g : Column) (r : ℝ) (i j : Bool) (z w : ℂ) :
    |g.v r i j z - g.v r i j w| ≤ dist z w := by
  rw [dist_eq_norm]
  cases j
  · simp only [v,Bool.false_eq_true,↓reduceIte,sub_sub_sub_cancel_right,← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  · simp only [v,↓reduceIte,sub_sub_sub_cancel_left]
    rw [abs_sub_comm,← Complex.sub_im]
    exact Complex.abs_im_le_norm _

theorem tip_distance (g : Column) (r : ℝ) (i j : Bool) (z : ℂ) :
    ‖z - g.tip r i j‖ ≤ g.u i z + |g.v r i j z| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  simp only [tip,Complex.sub_re,Complex.sub_im,u]
  congr 1
  · rw [← abs_neg (z.re - -g.anchor i)]
    congr 1
    ring
  · cases j
    · rfl
    · exact abs_sub_comm _ _

theorem Valid.rad_pos (h : g.Valid) (j : Bool) : 0 < g.rad j := by
  cases j
  · exact div_pos h.scale (by norm_num)
  · exact h.depth_pos

theorem Valid.rad_bounds (h : g.Valid) (j : Bool) : g.rad j ∈ Icc g.ρ (g.N/1000) := by
  have hle : g.ρ ≤ g.N/1000 := by linarith only [h.depth_le,h.scale]
  cases j
  · exact ⟨hle,le_rfl⟩
  · exact ⟨le_rfl,hle⟩

theorem mem_disk (h : g.Valid) :
    z ∈ g.disk r i j ↔ g.u i z^2 + g.v r i j z^2 < 2*g.rad j*g.v r i j z := by
  rw [disk,mem_ball,← sq_lt_sq₀ dist_nonneg (h.rad_pos j).le,
    dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,u,sq_abs]
  cases j <;> simp only [center,v,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> intro hx <;> linarith only [hx]

theorem disk_bounds (h : g.Valid) (hz : z ∈ g.disk r i j) :
    g.u i z < g.rad j ∧ 0 < g.v r i j z ∧ g.v r i j z < 2*g.rad j := by
  have hx := (mem_disk h).mp hz
  have hv : 0 < g.v r i j z := pos_of_mul_pos_right
    ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hx)
    (mul_nonneg zero_le_two (h.rad_pos j).le)
  refine ⟨(sq_lt_sq₀ (abs_nonneg _) (h.rad_pos j).le).mp ?_,hv,lt_of_mul_lt_mul_right ?_ hv.le⟩
  · linarith only [hx,sq_nonneg (g.v r i j z - g.rad j)]
  · linarith only [hx,sq_nonneg (g.u i z)]

theorem disk_joint (g : Column) (r : ℝ) (i j : Bool) : g.disk r i j ⊆ g.J r := by
  intro z hz
  cases i <;> cases j <;> simp only [J,Set.mem_union] <;> tauto

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
