module

public import StressTensor.Separation.Frequency
public import StressTensor.Separation.Level
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A first descendant raises the angular bandwidth by at most one.
Only one circle subgroup is needed for the two-point collision argument. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open QFTInfra.Foundation UniqueCFT.Radial Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x : Space μ}

def angularSpace (d : ℝ) : Submodule ℝ (Space μ) where
  carrier := {x | ∀ F : Space μ →L[ℝ] ℝ,
    Frequencies d (fun t => (F (turn hμ 0 1 (t/2) x) : ℂ))}
  zero_mem' := by
    intro F
    simpa only [map_zero, Complex.ofReal_zero] using
      (show Frequencies d (fun _ => (0 : ℂ)) from frequencies_zero d)
  add_mem' := by
    intro x y hx hy F
    simp only [map_add, Complex.ofReal_add]
    exact (hx F).add (hy F)
  smul_mem' := by
    intro c x hx F
    simp only [map_smul, smul_eq_mul, Complex.ofReal_mul]
    exact (hx F).smul c

theorem angularSpace_iff :
    x ∈ angularSpace hμ d ↔ ∀ F : Space μ →L[ℝ] ℝ,
      Frequencies d (fun t => (F (turn hμ 0 1 (t/2) x) : ℂ)) := Iff.rfl

theorem turn_mode (hx : Mode hcf.1 d x) (t : ℝ) : Mode hcf.1 d (turn hμ 0 1 (t/2) x) :=
  (hx.reflect_mode hμ _).reflect_mode hμ _

theorem plane_decomposition (v : Point 2) (t : ℝ) :
    planeTurn 0 1 (t/2) v = Real.cos t • (![v 0, v 1, 0] : Point 2) +
      Real.sin t • (![-v 1, v 0, 0] : Point 2) + (![0, 0, v 2] : Point 2) := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases hi with rfl | rfl | rfl
  · rw [planeTurn_i (by decide : (0 : Fin 3) ≠ 1)]
    simp [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), sub_eq_add_neg]
  · rw [planeTurn_j (by decide : (0 : Fin 3) ≠ 1)]
    simp [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), add_comm]
  rw [planeTurn_other (by decide) (by decide)]
  simp

theorem rotate_descendant (hx : Mode hcf.1 d x) (v : Point 2) (t : ℝ) :
    turn hμ 0 1 (t/2) (descendant hμ hcf.1 d v x) =
      Real.cos t • descendant hμ hcf.1 d ![v 0, v 1, 0] (turn hμ 0 1 (t/2) x) +
      Real.sin t • descendant hμ hcf.1 d ![-v 1, v 0, 0] (turn hμ 0 1 (t/2) x) +
      descendant hμ hcf.1 d ![0, 0, v 2] (turn hμ 0 1 (t/2) x) := by
  have h := turn_mode hμ hcf hx t
  rw [turn_apply, reflect_descendant, reflect_descendant]
  change descendant hμ hcf.1 d (planeTurn 0 1 (t/2) v) (turn hμ 0 1 (t/2) x) = _
  rw [plane_decomposition, descendant_add_direction hμ hcf h, descendant_direction hμ hcf h]

theorem descendant_angular (hx : Mode hcf.1 d x) (ha : x ∈ angularSpace hμ d) (v : Point 2) :
    descendant hμ hcf.1 d v x ∈ angularSpace hμ (d + 1) := by
  intro F
  have hf (w : Point 2) : Frequencies d
      (fun t => (F (descendant hμ hcf.1 d w (turn hμ 0 1 (t/2) x)) : ℂ)) := by
    obtain ⟨G,hG⟩ := lift_derivative hμ hcf d w F
    have hg := (angularSpace_iff hμ).mp ha G
    simp_rw [hG _ (turn_mode hμ hcf hx _)] at hg
    exact hg
  simp only [rotate_descendant hμ hcf hx, map_add, map_smul, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul]
  exact (((hf _).cos_mul).add ((hf _).sin_mul)).add ((hf _).mono (by linarith))

end StressTensor.Separation
end
