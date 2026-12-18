module

public import StressTensor.Affine.Collision.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounding the geometric widths, including widths below one mesh.
A radius of one is a cost index only, with silent shell of radius zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

/-- The ratio between successive clusters dominates the transfer
factor. The last constant also pays for tiny widths and for rounding. -/
structure Plan (b : ℕ) (A L : ℝ) : Prop where
  positive : 2 ≤ b
  gap : 4096 * (b : ℝ) ≤ A
  room : 64 * A * (A * (A + 1)) ≤ L

/-- An unresolved width is charged the cost at one lattice spacing. -/
def depth (A z : ℝ) : ℕ := if z < A then 1 else ⌊z / 32⌋₊

/-- Enclosing radius for either a pair or a triple. -/
def surround (z : ℝ) : ℕ := ⌈2 * z⌉₊ + 8

theorem surround_lower (z : ℝ) : 2 * z + 8 ≤ (surround z : ℝ) := by
  unfold surround
  push_cast
  exact add_le_add_left (Nat.le_ceil _) _

theorem surround_upper {z : ℝ} (h : 0 ≤ z) : (surround z : ℝ) ≤ 2 * z + 9 := by
  unfold surround
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * z by positivity)]

theorem surround_large (z : ℝ) : 4 ≤ surround z := by unfold surround; omega

theorem depth_one {A z : ℝ} (h : z < A) : depth A z = 1 := ite_eq_left h

namespace Plan

variable {b : ℕ} {A L z v w R : ℝ} (h : Plan b A L)
include h

theorem large : 4096 ≤ A := by
  have hp : 2 ≤ (b : ℝ) := by exact_mod_cast h.positive
  linarith [h.gap]

theorem pos : 0 < A := by linarith [h.large]

theorem square : 32 * A * A ≤ L := by
  have ha : 1 ≤ A := by linarith [h.large]
  have hl : 1 ≤ A + 1 := by linarith
  calc
    _ ≤ 64 * A * A := by gcongr; linarith
    _ ≤ 64 * A * A * (A + 1) := le_mul_of_one_le_right (by positivity) hl
    _ = 64 * A * (A * (A + 1)) := by ring
    _ ≤ _ := h.room

theorem linear : 32 * A ≤ L :=
  (le_mul_of_one_le_right (by linarith [h.large]) (by linarith [h.large] : 1 ≤ A)).trans h.square

theorem one_le : 1 ≤ L := by linarith [h.linear, h.large]

theorem big (hz : A ≤ z) :
    4 ≤ depth A z ∧ 32 * (depth A z : ℝ) ≤ z ∧ z ≤ 64 * (depth A z : ℝ) := by
  have hp : 0 ≤ z / 32 := by linarith [h.large]
  rw [depth, ite_eq_right (not_lt.mpr hz)]
  have hl := Nat.lt_floor_add_one (z / 32)
  have hu := Nat.floor_le hp
  refine ⟨?_, by linarith, by linarith [h.large]⟩
  exact_mod_cast (show (4 : ℝ) ≤ ⌊z / 32⌋₊ by linarith [h.large])

theorem split (z : ℝ) : depth A z = 1 ∨ 4 ≤ depth A z := by
  rcases lt_or_ge z A with hz | hz
  · exact Or.inl (depth_one hz)
  exact Or.inr (h.big hz).1

theorem positive_depth (z : ℝ) : 0 < depth A z := by rcases h.split z with h' | h' <;> omega

theorem depth_le (hz : 0 ≤ z) : (depth A z : ℝ) ≤ z + 1 := by
  rcases lt_or_ge z A with hv | hv
  · rw [depth_one hv, Nat.cast_one]; linarith
  linarith [(h.big hv).2.1]

theorem scale (z : ℝ) : z ≤ A * (depth A z : ℝ) := by
  rcases lt_or_ge z A with hv | hv
  · rw [depth_one hv, Nat.cast_one, mul_one]; exact hv.le
  exact (h.big hv).2.2.trans (mul_le_mul_of_nonneg_right (by linarith [h.large])
    (Nat.cast_nonneg _))

theorem fits (hw : 0 < w) (hR : 1 ≤ R) (hz : z ≤ R)
    (hfit : w * R ≤ A * (A + 1) * z) : Fits L R w (depth A z) := by
  refine ⟨hw, h.positive_depth _, ?_, ?_⟩
  · rcases lt_or_ge z A with hv | hv
    · simpa only [depth_one hv, Nat.cast_one] using hR
    linarith [(h.big hv).2.1, h.large]
  have ha := h.pos
  have hl : A * (A + 1) * A ≤ L := by
    apply le_trans _ h.room
    nlinarith [show 0 < A * A * (A + 1) by positivity]
  exact hfit.trans ((mul_le_mul_of_nonneg_left (h.scale z) (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)))

theorem fits_self (hw : 0 < w) (hR : 1 ≤ R) (hw₁ : w ≤ 1) :
    Fits L R w (depth A (w * R)) :=
  h.fits hw hR (mul_le_of_le_one_left (by linarith) hw₁)
    (le_mul_of_one_le_left (by positivity) (by nlinarith [h.large]))

theorem depth_mono (hz : z ≤ v) : depth A z ≤ depth A v := by
  rcases lt_or_ge z A with ha | ha
  · rw [depth_one ha]; exact h.positive_depth _
  rw [depth, depth, ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr (ha.trans hz))]
  exact Nat.floor_mono (by linarith)

theorem shell_le (hz : 0 ≤ z) : (shell (depth A z) : ℝ) ≤ z / 32 := by
  rcases lt_or_ge z A with hv | hv
  · simp only [depth_one hv, shell, ite_true, Nat.cast_zero]; positivity
  rw [shell_eq (h.big hv).1]
  linarith [(h.big hv).2.1]

theorem shell_far {n : ℕ} (hn : z ≤ n + (2 : ℝ)) : shell (depth A z) ≤ n := by
  rcases lt_or_ge z A with hv | hv
  · simp [depth_one hv, shell]
  rw [shell_eq (h.big hv).1]
  exact_mod_cast (show (depth A z : ℝ) ≤ n by linarith [(h.big hv).2.1, h.large])

theorem transfer (hz : 0 ≤ z) (hv : A ≤ v) (hsep : A * z ≤ 4 * v) :
    b * surround z ≤ depth A v := by
  have hb := h.gap
  have h₁ := mul_le_mul_of_nonneg_right hb hz
  have h₂ := mul_le_mul_of_nonneg_left (surround_upper hz) (Nat.cast_nonneg b (α := ℝ))
  have hl := (h.big hv).2.2
  exact_mod_cast (show (b : ℝ) * (surround z : ℝ) ≤ depth A v by linarith)

theorem compare (hz : 0 ≤ z) (hv : 0 ≤ v) (hzv : z ≤ v) (hscale : v ≤ 4 * A * z) :
    depth A z ≤ surround v ∧ (surround v : ℝ) ≤ L * depth A z := by
  have h₁ : (1 : ℝ) ≤ depth A z := by exact_mod_cast h.positive_depth z
  have h₂ := mul_le_mul_of_nonneg_left (h.scale z) h.pos.le
  have h₃ := mul_le_mul_of_nonneg_right h.square (Nat.cast_nonneg (depth A z) (α := ℝ))
  have h₄ := mul_le_mul_of_nonneg_right h.linear (Nat.cast_nonneg (depth A z) (α := ℝ))
  have h₅ := h.scale z
  have h₆ := mul_le_mul_of_nonneg_left h₁ h.pos.le
  constructor
  · exact_mod_cast (show (depth A z : ℝ) ≤ surround v by
      linarith [h.depth_le hz, surround_lower v])
  · linarith [surround_upper hv, h.large]

theorem compare_self (hz : 0 ≤ z) :
    depth A z ≤ surround z ∧ (surround z : ℝ) ≤ L * depth A z :=
  h.compare hz hz le_rfl (le_mul_of_one_le_left hz (by linarith [h.large]))

end Plan
end StressTensor.Affine.Collision
end
