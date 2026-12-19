module

public import StressTensor.Separation.Descendant
public import StressTensor.Unitarity.Finite.RealAngle

/-! Fourier expansion at a prescribed real cutoff for the rotation of
a radial primary. The cutoff comes from a bound on angular speed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial StressTensor.Separation StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

private theorem fourier_of_speed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : ℝ → E →ₗᵢ[ℝ] E) (X : E →ₗ[ℝ] E)
    (hX : ∀ u v, ⟪X u, v⟫ = -⟪u, X v⟫) (h₀ : ∀ u, U 0 u = u)
    (ha : ∀ s t u, U (s+t) u = U s (U t u)) (hp : ∀ u, U (2*Real.pi) u = u)
    (hv : ∀ u, HasDerivAt (fun t => U t u) (X u) 0)
    {b : ℝ} (hs : ∀ v, v ≠ 0 → ‖X v‖ < b * ‖v‖)
    (u : E) (F : E →ₗ[ℝ] ℝ) : Frequencies b (fun t => (F (U t u) : ℂ)) :=
  Rotation.fourier (E := E)
    ⟨U, X, hX, h₀, ha, hp, fun t v => velocity_of_add U ha (hv v) t⟩ hs u F

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d b : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {i j : Fin 3}

/-- The parameter of the circle representation is twice the angle
argument of `turn`. -/
theorem turn_band_of_speed (hij : i ≠ j)
    (hJ : ∀ v : prim hμ hcf.1 d, v ≠ 0 → ‖J hμ hcf d i j v‖ < b * ‖v‖)
    (u : prim hμ hcf.1 d) (F : Space μ →L[ℝ] ℝ) :
    Frequencies b (fun t => (F (turn hμ i j (t/2) u.val) : ℂ)) := by
  have := prim_finite hμ hcf d
  exact fourier_of_speed (E := ↥(prim hμ hcf.1 d))
    (fun t => primTurn hμ hcf d i j (t/2)) (J hμ hcf d i j)
    (J_skew hμ hcf i j) (by intro v; rw [zero_div, primTurn_zero])
    (prim_angle_add hμ hcf hij) (prim_angle_period hμ hcf i j)
    (prim_angle_deriv hμ hcf hij) hJ u (F.toLinearMap.comp (prim hμ hcf.1 d).subtype)

end StressTensor.IsingIII.RadialSpin.Odd
end
