module

public import UniqueCFT.Geometry.Sector.Corners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Independent continuous truncation of angular cuts

The same multiplier is applied to every difference from the quadratic
roof. On each fixed closed annulus the multiplier is eventually one.
It vanishes near the central axis and outside a bounded interval.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge

def mask (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min (((n : ℝ)+1)*|x|-1) ((n : ℝ)-|x|)))

def trim (c t z : ℝ) (n : ℕ) (F : Profile) : Profile :=
  fun y => parabola t z c y - mask n (y-z) * (parabola t z c y - F y)

variable {c t z y : ℝ} {F A B C D : Profile}

theorem mask_nonneg (n : ℕ) (x : ℝ) : 0 ≤ mask n x := le_max_left _ _

theorem mask_le (n : ℕ) (x : ℝ) : mask n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem mask_mono (x : ℝ) : Monotone (fun n => mask n x) := by
  intro n m h
  have he : (n : ℝ) ≤ m := by exact_mod_cast h
  exact max_le_max le_rfl (min_le_min le_rfl (min_le_min
    (sub_le_sub_right (mul_le_mul_of_nonneg_right (add_le_add_left he _) (abs_nonneg x)) _)
    (sub_le_sub_right he _)))

theorem Fits.trim_le (h : Fits c t z F) (n : ℕ) : F ≤ trim c t z n F := by
  intro y
  unfold trim
  exact le_sub_comm.mpr (mul_le_of_le_one_left (sub_nonneg.mpr (h.upper y)) (mask_le n _))

theorem Fits.trim_anti (h : Fits c t z F) : Antitone (fun n => trim c t z n F) := by
  intro n m hnm y
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (mask_mono _ hnm)
    (sub_nonneg.mpr (h.upper y))) _

theorem Fits.trimmed (h : Fits c t z F) (n : ℕ) : Fits c t z (trim c t z n F) where
  continuous := by
    unfold Profile at F
    have hf := h.continuous
    unfold trim parabola mask
    fun_prop
  lower y := (h.lower y).trans (h.trim_le n y)
  upper y := sub_le_self _ (mul_nonneg (mask_nonneg n _) (sub_nonneg.mpr (h.upper y)))

theorem trim_eq (n : ℕ) (h₁ : 2 ≤ ((n : ℝ)+1)*|y-z|) (h₂ : |y-z| ≤ (n : ℝ)-1)
    (F : Profile) : trim c t z n F y = F y := by
  have h : mask n (y-z) = 1 := by
    unfold mask
    rw [min_eq_left (le_min (by linarith only [h₁]) (by linarith only [h₂])),
      max_eq_right zero_le_one]
  rw [trim, h, one_mul, sub_sub_cancel]

theorem trim_compact (c t z : ℝ) (n : ℕ) (F : Profile) :
    Trimmed c t z (trim c t z n F) := by
  have hp : 0 < (n : ℝ)+1 := by positivity
  refine ⟨1/((n:ℝ)+1),n,one_div_pos.mpr hp,fun y hy => ?_⟩
  have he : mask n (y-z) = 0 := by
    apply max_eq_left
    apply le_trans (min_le_right _ _)
    rcases hy with hy | hy
    · rw [le_div_iff₀ hp, mul_comm] at hy
      exact (min_le_left _ _).trans (sub_nonpos.mpr hy)
    · exact (min_le_right _ _).trans (sub_nonpos.mpr hy)
  rw [trim,he,zero_mul,sub_zero]

theorem Corners.trimmed (h : Corners c t z A B C D) (n : ℕ) :
    Corners c t z (trim c t z n A) (trim c t z n B) (trim c t z n C) (trim c t z n D) :=
  h.map (trim c t z n) (fun _ hf => hf.trimmed n)
    (fun _ _ he y hy => by rw [trim,trim,he y hy])
    (fun _ _ he y hy => by rw [trim,trim,he y hy])

end UniqueCFT.Geometry.Sector
end
