module

public import UniqueCFT.Lattice.Loop.ContactTightInset
public import UniqueCFT.Lattice.Loop.ContactReverseGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A flared polygonal collar leaves a positive margin around the
narrowed arms, while the part near the transverse cuts stays inside
the original narrow strip. Adding the two tangent disks makes the
resulting domain contractible about the midpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve Tight

variable {m L ρ r x y D t : ℝ} {o i b : Bool} {z w : ℂ}

def depth (r x : ℝ) := r + max 0 ((|x|-2*r)/4)

def offset (m L ρ : ℝ) (o : Bool) (z : ℂ) := height m o z - (L+ρ)

def core (m L ρ r : ℝ) (o : Bool) : Set ℂ :=
  {z | |side m z| < 2*ρ+r ∧ |offset m L ρ o z| < ρ + depth r (side m z)}

def room (m L ρ r : ℝ) (o : Bool) := core m L ρ r o ∪ joint m L ρ r o

theorem offset_eq (m L ρ : ℝ) (o b : Bool) (z : ℂ) :
    |offset m L ρ o z| = |high m L ρ o b z - (radius L ρ b+ρ)| := by
  cases b
  · rfl
  rw [offset,abs_sub_comm]
  simp only [high,radius,ite_true]
  congr 1
  ring

theorem depth_large (r x : ℝ) : r/2+|x|/4 ≤ depth r x := by
  rw [depth]
  linarith only [le_max_right (0:ℝ) ((|x|-2*r)/4)]

theorem depth_small (hx : |x| ≤ 2*r) : depth r x = r := by
  rw [depth,max_eq_left (by linarith only [hx] : (|x|-2*r)/4 ≤ 0),add_zero]

theorem depth_cont (m r : ℝ) : Continuous (fun z => depth r (side m z)) :=
  continuous_const.add (continuous_const.max
    (((side_continuous m).abs.sub continuous_const).div_const _))

theorem core_open (m L ρ r : ℝ) (o : Bool) : IsOpen (core m L ρ r o) :=
  (isOpen_lt (side_continuous m).abs continuous_const).inter
    (isOpen_lt ((lines_height m o).shift (L+ρ)).abs.cont (continuous_const.add (depth_cont m r)))

theorem room_open (m L ρ r : ℝ) (o : Bool) : IsOpen (room m L ρ r o) :=
  (core_open _ _ _ _ _).union ((base_open _ _ _ _ _ _).union (base_open _ _ _ _ _ _))

theorem cone_raise (hρ : 0 < ρ) (hD : 8*ρ ≤ D) (hx : |x| ≤ 2*ρ) (hy : 0 ≤ y)
    (he : D^2 < value ρ x y) : D-|x|/4 < y := by
  have hb : slack ρ x ≤ |x| := max_le (abs_nonneg _) (by linarith only [hρ])
  by_contra! hn
  rw [value] at he
  have hs := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
  rw [← sq,sq_abs] at hs
  have hu := pow_le_pow_left₀ hy hn 2
  rw [sub_sq,div_pow,sq_abs] at hu
  linarith only [hs,hu,he,mul_le_mul_of_nonneg_left hb hρ.le,
    mul_le_mul_of_nonneg_right hD (abs_nonneg x),mul_nonneg hρ.le (abs_nonneg x)]

namespace Size
variable (s : Size L ρ r)
include s

theorem whole_cone (hz : z ∈ tightWhole m L ρ o) :
    |offset m L ρ o z| < ρ+|side m z|/4 := by
  have hh := tightWhole_sub m L ρ o hz
  have hs : z ∈ shape m L ρ o univ := by
    rcases hz with (hz|hz)|hz
    · exact piece_shape s.pos (mem_univ _) hz
    · exact base_shape s.pos hz
    exact piece_shape s.pos (mem_univ _) hz
  have h (b : Bool) := cone_raise s.pos (s.lower b) (whole_box hh).1.le
    (s.high_pos hh b) (hs.2.2 b)
  have hl : L-|side m z|/4 < height m o z := h false
  have hu : 10*ρ-|side m z|/4 < L+12*ρ-height m o z := h true
  rw [offset]
  exact abs_lt.mpr (by constructor <;> linarith only [hl,hu])

theorem core_thick (m : ℝ) (o : Bool) :
    thickening (δ r) (tightWhole m L ρ o) ⊆ core m L ρ r o := by
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  have hx := (whole_box (tightWhole_sub _ _ _ _ hw)).1
  have hy := abs_lt.mp ((height_dist m o z w).trans_lt hd)
  have he := abs_lt.mp (s.whole_cone hw)
  rw [offset] at he
  refine ⟨?_,?_⟩
  · linarith only [side_change m z w,hx,hd,s.tiny,s.rad,s.thin]
  rw [offset]
  apply abs_lt.mpr
  constructor <;> linarith only [he.1,he.2,hy.1,hy.2,
    side_change m w z,dist_comm z w,hd,s.tiny,s.rad,depth_large r (side m z)]

theorem inside_room (m : ℝ) (o : Bool) : closure (tightWhole m L ρ o) ⊆ room m L ρ r o :=
  ((closure_subset_thickening s.positive _).trans (s.core_thick m o)).trans subset_union_left

theorem room_box (hz : z ∈ room m L ρ r o) : z ∈ box m L ρ o := by
  rcases hz with hz|hz|hz
  · have hu : depth r (side m z) ≤ ρ := by
      unfold depth
      rw [← le_sub_iff_add_le',max_le_iff]
      constructor <;> linarith only [hz.1,s.thin,s.rad]
    have hv := abs_lt.mp hz.2
    rw [offset] at hv
    exact ⟨by linarith only [hz.1,s.rad,s.thin],abs_lt.mpr (by constructor <;> linarith only [hu,hv.1,hv.2,s.pos])⟩
  · exact s.base_box hz
  exact s.base_box hz

theorem room_bounded (m : ℝ) (o : Bool) : Bornology.IsBounded (room m L ρ r o) :=
  isBounded_iff_forall_norm_le.mpr ⟨20,fun _ hz => s.in_bound (s.room_box hz)⟩

theorem core_collar (hz : z ∈ core m L ρ r o) : z ∈ collar m L ρ r o := by
  refine ⟨s.room_box (Or.inl hz),?_⟩
  by_cases hh : 3*r/2 < |side m z|
  · exact Or.inl hh
  refine Or.inr fun b => ?_
  have he := hz.2
  rw [depth_small (by linarith only [le_of_not_gt hh,s.rad] : |side m z| ≤ 2*r),
    offset_eq m L ρ o b] at he
  linarith only [(abs_lt.mp he).1,s.positive]

end Size
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
