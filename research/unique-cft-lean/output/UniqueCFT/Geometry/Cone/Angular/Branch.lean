module

public import UniqueCFT.Geometry.Cone.Angular.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Folding opposite angular samples. Each child has an increasing
parameterization on [0,1], and the two parameter ranges have precisely
their midpoint in common. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone.Angular

open Set
open scoped Real

def high (s : ℝ) := (1 + Real.sqrt s) / 2
def low (s : ℝ) := (1 - Real.sqrt (1 - s)) / 2

theorem high_mono : Monotone high := by
  intro s t h
  unfold high
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (Real.sqrt_le_sqrt h)) (by norm_num)

theorem low_mono : Monotone low := by
  intro s t h
  unfold low
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl
    (Real.sqrt_le_sqrt (sub_le_sub le_rfl h))) (by norm_num)

@[simp] theorem high_zero : high 0 = 1/2 := by simp [high]
@[simp] theorem high_one : high 1 = 1 := by norm_num [high]
@[simp] theorem low_zero : low 0 = 0 := by simp [low]
@[simp] theorem low_one : low 1 = 1/2 := by simp [low]

theorem high_maps : MapsTo high (Icc 0 1) (Icc 0 1) := by
  intro x hx
  exact ⟨(by norm_num : 0 ≤ high 0).trans (high_mono hx.1),
    (high_mono hx.2).trans_eq high_one⟩

theorem low_maps : MapsTo low (Icc 0 1) (Icc 0 1) := by
  intro x hx
  exact ⟨low_zero.symm.trans_le (low_mono hx.1),
    (low_mono hx.2).trans (by norm_num : low 1 ≤ 1)⟩

private theorem z_double (θ : ℝ) : z (2*θ) = Real.cos θ ^ 2 := by
  rw [z,Real.cos_two_mul]
  ring

theorem high_eq (θ : ℝ) : high (z (2*θ)) = max (z θ) (z (θ+π)) := by
  rw [high,z_double,Real.sqrt_sq_eq_abs,z,z,Real.cos_add_pi]
  rcases le_total 0 (Real.cos θ) with h | h
  · rw [abs_of_nonneg h,max_eq_left (by linarith only [h])]
  · rw [abs_of_nonpos h,max_eq_right (by linarith only [h])]

theorem low_eq (θ : ℝ) : low (z (2*θ+π)) = min (z θ) (z (θ+π)) := by
  have hz : 1 - z (2*θ+π) = Real.cos θ ^ 2 := by
    rw [z,Real.cos_add_pi,Real.cos_two_mul]
    ring
  rw [low,hz,Real.sqrt_sq_eq_abs,z,z,Real.cos_add_pi]
  rcases le_total 0 (Real.cos θ) with h | h
  · rw [abs_of_nonneg h,min_eq_right (by linarith only [h])]
    ring
  · rw [abs_of_nonpos h,min_eq_left (by linarith only [h])]
    ring

/-- A field of phases, one for each point of the inverse-radius profile. -/
def shift (g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (θ y : ℝ) := g (z (θ - φ y)) y

def up (φ : ℝ → ℝ) (y : ℝ) := 2 * φ y
def down (φ : ℝ → ℝ) (y : ℝ) := 2 * φ y - π

variable {g : ℝ → ℝ → ℝ} (hg : MonotoneOn g (Icc 0 1)) (φ : ℝ → ℝ) (x : ℝ)

include hg

theorem upper :
    shift (g ∘ high) (up φ) x = shift g φ (x/2) ⊔ shift g φ (x/2+π) := by
  funext y
  simp only [shift,up,Function.comp_apply,Pi.sup_apply]
  rw [show x - 2*φ y = 2*(x/2 - φ y) by ring,high_eq,add_sub_right_comm]
  rcases le_total (z (x/2 - φ y)) (z (x/2 - φ y + π)) with h | h
  · rw [max_eq_right h,max_eq_right (hg (z_mem _) (z_mem _) h y)]
  · rw [max_eq_left h,max_eq_left (hg (z_mem _) (z_mem _) h y)]

theorem lower :
    shift (g ∘ low) (down φ) x = shift g φ (x/2) ⊓ shift g φ (x/2+π) := by
  funext y
  simp only [shift,down,Function.comp_apply,Pi.inf_apply]
  rw [show x - (2*φ y - π) = 2*(x/2 - φ y)+π by ring,low_eq,add_sub_right_comm]
  rcases le_total (z (x/2 - φ y)) (z (x/2 - φ y + π)) with h | h
  · rw [min_eq_left h,min_eq_left (hg (z_mem _) (z_mem _) h y)]
  · rw [min_eq_right h,min_eq_right (hg (z_mem _) (z_mem _) h y)]

end UniqueCFT.Geometry.Cone.Angular
end
