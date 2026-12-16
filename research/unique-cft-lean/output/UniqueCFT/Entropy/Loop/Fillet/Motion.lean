module

public import UniqueCFT.Entropy.Loop.Fillet.Graph
import Mathlib.Tactic.Linarith

/-! Exact change of coordinates from the joined shoulders to the graph
with parallel tails. Membership is compared in each vertical section
against its unique boundary point. This preserves strict inequalities
at the common tangent and both ends of the arcs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Real Set

variable {s u β : ℝ}

theorem mem_shape (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ)) (z : ℂ) :
    move u β z ∈ shape s u β ↔ z ∈ joint s β u β := by
  obtain ⟨w,hw,he⟩ := exists_boundary hs hu hb (move u β z).re
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  change (move u β w).re = (move u β z).re at hx
  change (move u β w).im = height s u β (move u β z).re at hy
  rw [move_re,move_re,sub_left_inj] at hx
  have hl := inverse_re β w
  have hr := inverse_im β w
  rw [hx] at hl hr
  have hm := intercept_mono hs hu hb
  change (move u β z).im < height s u β (move u β z).re ↔ _
  rw [← hy,move_im,move_im,add_lt_add_iff_right,mem_joint]
  constructor
  · intro h
    have h₁ : z.im < w.im := by
      linarith only [hr,inverse_im β z,mul_lt_mul_of_pos_left h (axis_angle_cos hb)]
    have h₂ : w.re < z.re := by
      linarith only [hl,inverse_re β z,mul_lt_mul_of_pos_left h (axis_angle_sin hb)]
    exact (hm h₁.le).trans_lt (hw.trans_lt h₂)
  intro h
  by_contra! h'
  have h₁ : w.im ≤ z.im := by
    linarith only [hr,inverse_im β z,mul_le_mul_of_nonneg_left h' (axis_angle_cos hb).le]
  have h₂ : z.re ≤ w.re := by
    linarith only [hl,inverse_re β z,mul_le_mul_of_nonneg_left h' (axis_angle_sin hb).le]
  exact ((hw.symm.trans_le (hm h₁)).trans_lt h).not_ge h₂

theorem pressure_shape (S : Finset Site → ℝ)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ)) (z : ℂ) :
    TwoSided.pressure S (shape s u β) (move u β z) =
      TwoSided.pressure S (joint s β u β) z :=
  TwoSided.pressure_motion S (Circle.exp (-β)) (shift u β) (mem_shape hs hu hb) z

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
