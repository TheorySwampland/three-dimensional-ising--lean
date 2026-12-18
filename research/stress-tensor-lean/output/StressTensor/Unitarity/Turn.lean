module

public import StressTensor.Unitarity.Turn.Conjugate
import StressTensor.Unitarity.Turn.Bracket

/-! The Lie brackets of the three real rotation generators. These hold
on the primary space at every radial energy, including an empty level. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {i j k : Fin 3}

theorem J_bracket (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : prim hμ hcf.1 d) :
    J hμ hcf d i j (J hμ hcf d i k x) - J hμ hcf d i k (J hμ hcf d i j x) =
      J hμ hcf d j k x := by
  have := prim_finite hμ hcf d
  exact bracket_of_conjugate (E := ↥(prim hμ hcf.1 d)) (primTurn hμ hcf d i j)
    (J hμ hcf d i j) (J hμ hcf d i k) (J hμ hcf d j k)
    (primTurn_zero hμ hcf i j) (J_deriv_prim hμ hcf hij) (J_skew hμ hcf i j)
    (J_conjugate hμ hcf hij hik hjk) x

theorem J_XY (x : prim hμ hcf.1 d) :
    J hμ hcf d 0 1 (J hμ hcf d 0 2 x) - J hμ hcf d 0 2 (J hμ hcf d 0 1 x) =
      J hμ hcf d 1 2 x :=
  J_bracket hμ hcf (by decide) (by decide) (by decide) x

private theorem swap_both {E : Type} [AddCommGroup E] [Module ℝ E]
    {X Y U V : E →ₗ[ℝ] E} (hX : ∀ x, U x = -X x) (hY : ∀ x, V x = -Y x)
    (x : E) : X (Y x) - Y (X x) = U (V x) - V (U x) := by
  simp only [hX, hY, map_neg, neg_neg]

private theorem swap_first {E : Type} [AddCommGroup E] [Module ℝ E]
    {X U : E →ₗ[ℝ] E} (hX : ∀ x, U x = -X x) (Y : E →ₗ[ℝ] E)
    (x : E) : Y (X x) - X (Y x) = U (Y x) - Y (U x) := by
  simp only [hX, map_neg, neg_sub_neg]

theorem J_YZ (x : prim hμ hcf.1 d) :
    J hμ hcf d 0 2 (J hμ hcf d 1 2 x) - J hμ hcf d 1 2 (J hμ hcf d 0 2 x) =
      J hμ hcf d 0 1 x := by
  have h := J_bracket hμ hcf (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) x
  exact (swap_both (E := ↥(prim hμ hcf.1 d)) (J_swap hμ hcf 2 0)
    (J_swap hμ hcf 2 1) x).trans h

theorem J_ZX (x : prim hμ hcf.1 d) :
    J hμ hcf d 1 2 (J hμ hcf d 0 1 x) - J hμ hcf d 0 1 (J hμ hcf d 1 2 x) =
      J hμ hcf d 0 2 x := by
  have h := J_bracket hμ hcf (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) x
  exact (swap_first (E := ↥(prim hμ hcf.1 d)) (J_swap hμ hcf 1 0)
    (J hμ hcf d 1 2) x).trans h

end StressTensor.Unitarity
end
