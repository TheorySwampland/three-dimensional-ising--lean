module

public import UniqueCFT.Lattice.Loop.ContactPort
public import UniqueCFT.Lattice.Loop.ContactCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! In a reversed bridge the two conditioning arcs belong to different
circles. The signed height measured from the center of each circle
increases towards the crossing on that arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve

variable {m L ρ r : ℝ} {o i b : Bool} {z w : ℂ}

structure Size (L ρ r : ℝ) : Prop where
  range : L ∈ Icc (1/8 : ℝ) 12
  pos : 0 < ρ
  small : 200*ρ ≤ 1/32
  rad : 0 < r
  thin : 200*r ≤ ρ

def δ (r : ℝ) := r^2/200

def whole (m L ρ : ℝ) (o : Bool) :=
  innerPiece m L ρ o false ∪ innerBase m L ρ o ∪ innerPiece m L ρ o true

def radius (L ρ : ℝ) (b : Bool) : ℝ := if b then 10*ρ else L

def level (L ρ : ℝ) (b : Bool) : ℝ := if b then -(L+2*ρ) else L

def face (o b : Bool) : Bool := if b then !o else o

def high (m L ρ : ℝ) (o b : Bool) (z : ℂ) : ℝ :=
  if b then L+12*ρ-height m o z else height m o z

def localFrame (m L ρ r : ℝ) (o b : Bool) :=
  outerFrame m (level L ρ b) r (face o b)

def base (m L ρ r : ℝ) (o b : Bool) :=
  outerBase m (level L ρ b) r (face o b)

def piece (m L ρ r : ℝ) (o b i : Bool) : Set ℂ :=
  {z | 0 < orient i (side m z) ∧ orient i (side m z) < 3*r ∧
    |high m L ρ o b z - (radius L ρ b - r)| < r ∧
    r < ‖localFrame m L ρ r o b z‖}

def joint (m L ρ r : ℝ) (o : Bool) :=
  base m L ρ r o false ∪ base m L ρ r o true

def rim (m L ρ r : ℝ) (o : Bool) :=
  {z | ‖localFrame m L ρ r o false z‖ = r} ∪ {z | ‖localFrame m L ρ r o true z‖ = r}

theorem level_eq (m L ρ r : ℝ) (o b : Bool) (z : ℂ) :
    height m (face o b) z - (level L ρ b - r) =
      high m L ρ o b z - (radius L ρ b - r) := by
  cases b
  · rfl
  simp only [face,level,radius,high,ite_true,height,orient_not]
  ring

theorem frame_sq (m L ρ r : ℝ) (o b : Bool) (z : ℂ) :
    ‖localFrame m L ρ r o b z‖^2 =
      side m z ^ 2 + (high m L ρ o b z - (radius L ρ b - r))^2 := by
  rw [localFrame,outerFrame_sq,level_eq]

theorem mem_base : z ∈ base m L ρ r o b ↔ ‖localFrame m L ρ r o b z‖ < r := by
  rw [base,outerBase,mem_preimage,mem_ball,dist_zero_right]
  rfl

theorem base_bound (hz : z ∈ base m L ρ r o b) :
    |side m z| < r ∧ |high m L ρ o b z - (radius L ρ b-r)| < r := by
  have h := outerBase_bound hz
  rwa [level_eq] at h

theorem piece_subset : piece m L ρ r o b i ⊆ outerPiece m (level L ρ b) r (face o b) i := by
  intro z hz
  exact outerPiece_of_rect hz.1 (by rw [mul_comm]; exact hz.2.1)
    (by rw [level_eq]; exact hz.2.2.1) hz.2.2.2

theorem base_joint (hz : z ∈ base m L ρ r o b) : z ∈ joint m L ρ r o := by
  cases b
  · exact Or.inl hz
  exact Or.inr hz

theorem mem_rim (hz : ‖localFrame m L ρ r o b z‖ = r) : z ∈ rim m L ρ r o := by
  cases b
  · exact Or.inl hz
  exact Or.inr hz

theorem inner_whole (hz : z ∈ innerBase m L ρ o) : z ∈ whole m L ρ o :=
  Or.inl (Or.inr hz)

theorem piece_whole (hz : z ∈ innerPiece m L ρ o i) : z ∈ whole m L ρ o := by
  cases i
  · exact Or.inl (Or.inl hz)
  exact Or.inr hz

theorem inner_outside (hz : z ∈ innerBase m L ρ o) (b : Bool) :
    radius L ρ b ^ 2 < side m z ^ 2 + high m L ρ o b z ^ 2 := by
  cases b
  · exact hz.2.2.1
  simp only [radius,high,ite_true]
  rw [sub_sq_comm]
  exact hz.2.2.2

theorem side_piece (hz : z ∈ innerPiece m L ρ o i) : ρ/2 < |side m z| ∧ |side m z| < 2*ρ := by
  rw [← abs_orient i]
  have hp : 0 < orient i (side m z) := by linarith only [hz.1,hz.2.1]
  rw [abs_of_pos hp]
  exact ⟨hz.1,hz.2.1⟩

theorem central (hz : z ∈ whole m L ρ o) (hs : |side m z| ≤ ρ/2) :
    z ∈ innerBase m L ρ o := by
  rcases hz with (h|h)|h
  · exact ((side_piece h).1.not_ge hs).elim
  · exact h
  exact ((side_piece h).1.not_ge hs).elim

theorem inner_disjoint (m L ρ : ℝ) (o i : Bool) :
    Disjoint (innerPiece m L ρ o i) (innerBase m L ρ o) :=
  disjoint_left.mpr fun _ h k => (side_piece h).1.not_ge k.1.le

theorem inner_gap (m L ρ : ℝ) (o : Bool) :
    Disjoint (innerPiece m L ρ o false) (innerPiece m L ρ o true) := by
  apply disjoint_left.mpr
  intro z h k
  have he := orient_not false (side m z)
  change orient true (side m z) = _ at he
  linarith only [he,h.1,h.2.1,k.1]

namespace Size
variable (s : Size L ρ r)
include s

theorem tiny : 32 * δ r ≤ r := cut_price_small s.rad (by linarith only [s.small,s.thin])

theorem positive : 0 < δ r := div_pos (sq_pos_of_pos s.rad) (by norm_num)

theorem lower (b : Bool) : 8*ρ ≤ radius L ρ b := by
  cases b <;> simp only [radius,ite_true,Bool.false_eq_true,ite_false] <;>
    linarith only [s.range.1,s.small,s.pos]

theorem lower' (b : Bool) : 8*r ≤ radius L ρ b := by
  linarith only [s.lower b,s.thin,s.rad]

theorem upper (b : Bool) : radius L ρ b ≤ 20 := by
  cases b <;> simp only [radius,ite_true,Bool.false_eq_true,ite_false] <;>
    linarith only [s.range.2,s.small]

theorem ball_inside (hz : z ∈ base m L ρ r o b) :
    side m z ^ 2 + high m L ρ o b z ^ 2 < radius L ρ b ^ 2 := by
  have h := (sq_lt_sq₀ (norm_nonneg _) s.rad.le).mpr (mem_base.mp hz)
  rw [frame_sq] at h
  have hd : high m L ρ o b z ≤ radius L ρ b :=
    by linarith only [(abs_lt.mp (base_bound hz).2).2]
  have he : 0 ≤ radius L ρ b - r := by linarith only [s.lower' b,s.rad]
  linarith only [h,mul_le_mul_of_nonneg_left hd he]

theorem base_outside (hz : z ∈ base m L ρ r o b) : z ∉ whole m L ρ o := by
  intro hu
  have hs : |side m z| ≤ ρ/2 := by linarith only [(base_bound hz).1,s.thin,s.rad]
  exact (s.ball_inside hz).not_ge (inner_outside (central hu hs) b).le

end Size
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
