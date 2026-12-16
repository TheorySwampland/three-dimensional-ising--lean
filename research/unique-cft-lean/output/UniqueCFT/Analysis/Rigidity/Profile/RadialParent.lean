module

public import UniqueCFT.Analysis.Rigidity.Profile.Envelope
import Mathlib.Tactic.Linarith

/-! Each lattice point belongs to the block above its coordinatewise
Euclidean quotient. Away from a fixed ball the size drops by a fixed
factor, uniformly in the integral scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι : Type*} {b n : ℕ} {x y : Grid ι}

def parent (b : ℕ) (y : Grid ι) : Grid ι := fun i => y i / (b:ℤ)

theorem parent_cell (hb : 2 ≤ b) (y : Grid ι) :
    Block (b-1) (b • parent b y) y := by
  intro i
  have hp : (0:ℤ) < b := by omega
  simp only [Pi.smul_apply,parent]
  rw [nsmul_eq_mul,mul_comm,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
  refine ⟨Int.ediv_mul_le _ hp.ne',?_⟩
  have hh := (Int.ediv_lt_iff_lt_mul hp).mp (Int.lt_add_one_iff.mpr (le_refl (y i / (b:ℤ))))
  rw [add_mul,one_mul] at hh
  omega

theorem parent_block (hb : 2 ≤ b) (y : Grid ι) : Block b (b • parent b y) y :=
  (parent_cell hb y).mono (Nat.sub_le _ _)

variable [Fintype ι]

theorem block_extent (h : Block n x y) :
    extent x ≤ (1+(n:ℝ))*extent y ∧ extent y ≤ (1+(n:ℝ))*extent x :=
  ⟨size_near (by rw [dist_comm]; exact h.distance),size_near h.distance⟩

theorem parent_extent (hb : 2 ≤ b) (y : Grid ι) :
    extent y ≤ (b:ℝ)*extent (parent b y) := by
  have h := (parent_cell hb y).distance
  rw [realPoint_smul,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,dist_eq_norm] at h
  have hu := norm_le_norm_sub_add (realPoint y) ((b:ℝ) • realPoint (parent b y))
  rw [norm_smul_of_nonneg (Nat.cast_nonneg _)] at hu
  unfold extent
  linarith only [h,hu]

theorem parent_extent_bound (hb : 2 ≤ b) (y : Grid ι) :
    extent (parent b y) ≤ 2 + extent y / 2 := by
  have h := (parent_cell hb y).distance
  rw [realPoint_smul,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,dist_comm,dist_eq_norm] at h
  have hu := norm_le_norm_sub_add ((b:ℝ) • realPoint (parent b y)) (realPoint y)
  rw [norm_smul_of_nonneg (Nat.cast_nonneg _)] at hu
  have ht : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hx : (b:ℝ)*extent (parent b y) ≤ 2*b + extent y := by
    unfold extent
    linarith only [h,hu]
  apply le_of_mul_le_mul_left _ (base_pos hb)
  linarith only [hx,mul_le_mul_of_nonneg_right ht (extent_pos y).le]

theorem parent_extent_upper (hb : 2 ≤ b) (y : Grid ι) (hy : 8 ≤ extent y) :
    extent (parent b y) ≤ (3/4:ℝ)*extent y := by
  linarith only [parent_extent_bound hb y,hy]

theorem parent_small (hb : 2 ≤ b) (y : Grid ι) (hy : 8 ≤ extent y) :
    ‖realPoint (parent b y)‖ < ‖realPoint y‖ := by
  have hu := parent_extent_upper hb y hy
  unfold extent at hy hu
  linarith only [hy,hu]

theorem parent_rank (hb : 2 ≤ b) (y : Grid ι) (hy : 8 ≤ extent y) :
    ⌊extent (parent b y)⌋₊ < ⌊extent y⌋₊ := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  linarith only [Nat.floor_le (extent_pos (parent b y)).le,Nat.lt_floor_add_one (extent y),
    parent_extent_upper hb y hy,hy]

end UniqueCFT.Rigidity.Profile
end
