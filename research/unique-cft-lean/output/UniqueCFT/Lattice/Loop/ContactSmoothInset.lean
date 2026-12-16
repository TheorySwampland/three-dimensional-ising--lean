module

public import UniqueCFT.Lattice.Loop.ContactSmoothRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The core of the collar contracts into itself. Under the same
contraction, a point of the closed tangent disk either stays strictly
inside the disk or reaches the core. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve Tight Filter
open scoped Topology

variable {m L ρ r x t : ℝ} {o b : Bool} {z : ℂ}

theorem offset_move (m L ρ t : ℝ) (o : Bool) (z : ℂ) :
    offset m L ρ o (t • z-(t-1) • middle m L ρ o) = t * offset m L ρ o z := by
  rw [offset,offset,height_move]
  ring

theorem depth_move (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    t * depth r x ≤ depth r (t*x) := by
  rw [depth,depth,abs_mul,abs_of_pos ht.1]
  have he := mul_lt_mul_of_pos_right ht.2 hr
  rw [one_mul] at he
  rcases le_total 0 ((|x|-2*r)/4) with h|h
  · rw [max_eq_right h]
    linarith only [he,le_max_right (0:ℝ) ((t*|x|-2*r)/4)]
  rw [max_eq_left h,add_zero]
  exact he.le.trans (le_add_of_nonneg_right (le_max_left _ _))

theorem core_close (hz : z ∈ closure (core m L ρ r o)) :
    |side m z| ≤ 2*ρ+r ∧ |offset m L ρ o z| ≤ ρ + depth r (side m z) := by
  refine closure_minimal (s := core m L ρ r o)
    (t := {z | |side m z| ≤ 2*ρ+r ∧ |offset m L ρ o z| ≤ ρ + depth r (side m z)})
    (fun _ h => ⟨h.1.le,h.2.le⟩) ?_ hz
  exact (isClosed_le (side_continuous m).abs continuous_const).inter
    (isClosed_le ((lines_height m o).shift (L+ρ)).abs.cont (continuous_const.add (depth_cont m r)))

theorem base_close (hz : z ∈ closure (base m L ρ r o b)) :
    side m z ^ 2 + (high m L ρ o b z - (radius L ρ b - r))^2 ≤ r^2 := by
  have he : ‖localFrame m L ρ r o b z‖ ≤ r :=
    closure_minimal (s := base m L ρ r o b)
      (fun _ h => (mem_base.mp h).le)
      (isClosed_le (frame_cont m L ρ r o b).norm (continuous_const (y := r))) hz
  rw [← frame_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

namespace Size

variable (s : Size L ρ r)
include s

theorem contract_core (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ closure (core m L ρ r o)) :
    t • z-(t-1) • middle m L ρ o ∈ core m L ρ r o := by
  obtain ⟨hx,hy⟩ := core_close hz
  rw [core,mem_ofPred_eq,side_move,offset_move,abs_mul,abs_mul,abs_of_pos ht.1]
  refine ⟨(mul_le_mul_of_nonneg_left hx ht.1.le).trans_lt
    (mul_lt_of_lt_one_left (by linarith only [s.pos,s.rad]) ht.2),?_⟩
  refine (mul_le_mul_of_nonneg_left hy ht.1.le).trans_lt ?_
  rw [mul_add]
  exact add_lt_add_of_lt_of_le (mul_lt_of_lt_one_left s.pos ht.2)
    (depth_move s.rad ht _)

theorem contract_disk (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ closure (base m L ρ r o b)) :
    t • z-(t-1) • middle m L ρ o ∈ room m L ρ r o := by
  let u := t • z-(t-1) • middle m L ρ o
  let D := radius L ρ b
  let y := high m L ρ o b z
  let v := high m L ρ o b u
  have hx : side m u = t*side m z := side_move _ _ _ _ _ _
  have hv : v = t*y-(t-1)*(D+ρ) := high_move _ _ _ _ _ _ _
  have hs : side m z ^ 2 + (y-(D-r))^2 ≤ r^2 := base_close hz
  have h₁ : |y-(D-r)| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) s.rad.le,sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hs
  have h₂ : |side m z| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) s.rad.le,sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hs
  have hu : |side m u| < r := by
    rw [hx,abs_mul,abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left h₂ ht.1.le).trans_lt (mul_lt_of_lt_one_left s.rad ht.2)
  rcases lt_or_ge (D-r) v with h|h
  · left
    have h₃ : v ≤ D+ρ := by
      linarith only [hv,mul_le_mul_of_nonneg_left
        (show y ≤ D+ρ by linarith only [(abs_le.mp h₁).2,s.pos]) ht.1.le]
    change u ∈ core m L ρ r o
    refine ⟨by linarith only [hu,s.rad,s.thin],?_⟩
    rw [depth_small (by linarith only [hu,s.rad] : |side m u| ≤ 2*r),offset_eq m L ρ o b]
    change |v-(D+ρ)| < ρ+r
    exact abs_lt.mpr (by constructor <;> linarith only [h,h₃,s.pos,s.rad])
  right
  apply base_joint (b := b)
  rw [mem_base,← sq_lt_sq₀ (norm_nonneg _) s.rad.le,frame_sq]
  change side m u ^ 2 + (v-(D-r))^2 < r^2
  have hh : |v-(D-r)| ≤ t*|y-(D-r)| := by
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hv,mul_le_mul_of_nonneg_left (neg_le_abs (y-(D-r))) ht.1.le,
      mul_lt_mul_of_pos_right ht.2 s.pos,mul_lt_mul_of_pos_right ht.2 s.rad]
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,sq_abs] at he
  rw [hx,mul_pow]
  refine (add_le_add le_rfl he).trans_lt ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left (sq_pos_of_pos s.rad)
      (pow_lt_one₀ ht.1.le ht.2 (by decide : 2 ≠ 0)))

theorem room_inset (m : ℝ) (o : Bool) :
    Inset (room m L ρ r o) (middle m L ρ o) := by
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with t ht hp z hz
  rw [room,joint,closure_union,closure_union] at hz
  rcases hz with hz|hz|hz
  · exact Or.inl (s.contract_core ⟨hp,ht⟩ hz)
  · exact s.contract_disk ⟨hp,ht⟩ hz
  exact s.contract_disk ⟨hp,ht⟩ hz

end Size
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
