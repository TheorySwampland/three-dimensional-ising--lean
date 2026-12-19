module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Pair.Line
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An energy gap of two gives half the diagonal of the second
directional derivative pairing. Symmetrizing the bilinear form does
not require a commutator formula for the two translations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open Filter Set QFTInfra.Foundation UniqueCFT.Radial StressTensor.Unitarity StressTensor.Separation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {u v : Space μ}

private theorem raised_two (hv : Mode hcf.1 1 v) (x : Point 2) :
    Mode hcf.1 2 (descendant hμ hcf.1 1 x v) := by
  simpa only [one_add_one_eq_two] using descendant_mode hμ hcf hv x

private theorem second_form (u : Space μ) (hv : Mode hcf.1 1 v) :
    ∃ Q : Point 2 →ₗ[ℝ] Point 2 →ₗ[ℝ] ℝ, ∀ x y,
      Q x y = ⟪u, descendant hμ hcf.1 2 y (descendant hμ hcf.1 1 x v)⟫ := by
  have h := raised_two hμ hcf hv
  refine ⟨LinearMap.mk₂ ℝ
    (fun x y => ⟪u, descendant hμ hcf.1 2 y (descendant hμ hcf.1 1 x v)⟫)
    ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  · intro x y z
    obtain ⟨G, hG⟩ := lift_derivative hμ hcf 2 z (innerSL ℝ u)
    simp only [innerSL_apply_apply] at hG
    rw [← hG _ (h (x+y)), ← hG _ (h x), ← hG _ (h y),
      descendant_add_direction hμ hcf hv, map_add]
  · intro c x y
    obtain ⟨G, hG⟩ := lift_derivative hμ hcf 2 y (innerSL ℝ u)
    simp only [innerSL_apply_apply] at hG
    rw [← hG _ (h (c • x)), ← hG _ (h x), descendant_smul_direction hμ hcf hv, map_smul]
  · intro x y z
    rw [descendant_add_direction hμ hcf (h x), inner_add_right]
  · intro c x y
    rw [descendant_smul_direction hμ hcf (h x)]
    exact real_inner_smul_right u _ c

theorem quadratic_pair (hu : Mode hcf.1 3 u) (hv : Mode hcf.1 1 v) :
    ∃ B : Point 2 →ₗ[ℝ] Point 2 →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      ∀ x, radius x < 1 → ⟪u, fieldAt hμ hcf.1 1 v x⟫ = B x x := by
  obtain ⟨Q, hQ⟩ := second_form hμ hcf u hv
  refine ⟨(1/4 : ℝ) • (Q + Q.flip), ?_, ?_⟩
  · intro x y
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply]
    rw [add_comm]
  intro x hx
  have he := pair_segment hμ hcf hv hx (u := u)
    (P := fun t => t ^ 2 * (Q x x / 2)) (by
      intro t ht
      rw [one_add_one_eq_two, linear_value hμ hcf hu (raised_two hμ hcf hv x) ht,
        ← hQ, map_smul, smul_eq_mul]
      convert ((hasDerivAt_id' t).fun_pow 2).mul_const (Q x x / 2) using 1
      norm_num
      ring)
  rw [mode_orthogonal hμ hcf hu hv (by norm_num), zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_self, one_pow, one_mul] at he
  rw [sub_eq_zero.mp he]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, smul_eq_mul]
  ring

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
