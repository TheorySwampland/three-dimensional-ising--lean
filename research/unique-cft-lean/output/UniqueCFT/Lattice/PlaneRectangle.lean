module

public import UniqueCFT.Lattice.PlaneShellProduct
public import UniqueCFT.Lattice.Mixing.ShellCost
public import UniqueCFT.Lattice.Pinned.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform product domination for arbitrary pinned rectangles

Both separating shells are built inside the actual free box. No extra
room beyond the boundary of the box is needed. The constants work for
every box, pin pattern, aspect ratio, rotation and translation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open PlaneShell Entropy Filter
open QFTModel.Ising3D (CriticalState)

/-- Allocate one sixteenth of the rectangular gap as a shell unit. -/
private theorem rectangle_cost {C : ℝ} (hC : 0 < C) (L d : ℝ) :
    2 * C * (1 + L / (d / 16)) ≤ 32 * C * (1 + L / d) := by
  rw [div_div_eq_mul_div, mul_comm L 16, mul_div_assoc]
  linarith

theorem exists_planeRectangleProductBound (ν : CriticalState) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧ ∀ (n : ℕ) (ω : Circle × ℂ),
      planeRectangleProductBound n (Sweep.position ω) C d₀ := by
  obtain ⟨C, a₀, hC, ha₀, hcover⟩ := exists_background_shell ν
  refine ⟨32 * C, 16 * a₀, by linarith, by linarith, ?_⟩
  intro n ω x y l t d hl ht _ hd hd₀ k P Q hk hp hq hpq hP hQ p
  have ha : a₀ ≤ d / 16 := by linarith
  let G := rectangle ω x y l t (d / 16) hl (ha₀.trans ha)
  have hc : G.Cover n C := hcover n ω x y l t (d / 16) hl ht ha
  have h₁ : ∀ i ∈ P, G.level (planeEmbed i) ≤ G.a := by
    intro i hi
    exact (r_of_inRectangle (hP i hi)).trans (by change 0 ≤ d / 16; linarith)
  have h₂ : ∀ i ∈ Q, 15 * G.a ≤ G.level (planeEmbed i) := by
    intro i hi
    exact le_trans (show 15 * (d / 16) ≤ d by linarith) (r_of_outside (hQ i hi))
  exact (G.productBound hc hk hp hq hpq h₁ h₂ p).mono
    (Real.exp_le_exp.mpr (rectangle_cost hC (max l t) d))

/-- Uniform constants for the large-box rectangle estimates used by
the strip and sweep arguments. -/
theorem exists_planeRectangleDomination (ν : CriticalState) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧ PlaneRectangleDomination C d₀ := by
  obtain ⟨C, d₀, hC, hd, h⟩ := exists_planeRectangleProductBound ν
  exact ⟨C, d₀, hC, hd, PlaneRectangleDomination.of_uniform
    (fun ω => Eventually.of_forall (fun n => h n ω))⟩

end UniqueCFT
end
