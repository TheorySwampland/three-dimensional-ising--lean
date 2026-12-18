module

public import StressTensor.Unitarity.Finite.RealAngle
public import StressTensor.Unitarity.Main

/-! Every matrix coefficient on a positive-energy primary space has
a finite Fourier expansion with integral frequencies strictly below
that energy in absolute value. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

private theorem represent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : ℝ → E →ₗᵢ[ℝ] E) (X : E →ₗ[ℝ] E)
    (hX : ∀ u v, ⟪X u,v⟫ = -⟪u,X v⟫) (h₀ : ∀ u, U 0 u = u)
    (ha : ∀ s t u, U (s+t) u = U s (U t u)) (hp : ∀ u, U (2*π) u = u)
    (hv : ∀ u, HasDerivAt (fun t => U t u) (X u) 0)
    {d : ℝ} (hbound : ∀ v, v ≠ 0 → ‖X v‖ < d * ‖v‖)
    (u : E) (L : E →ₗ[ℝ] ℝ) :
    ∃ c : ℤ → ℂ, ∀ t : ℝ, (L (U t u) : ℂ) =
      ∑ k ∈ band d, c k * Complex.exp ((k:ℂ) * t * Complex.I) :=
  Rotation.fourier (E := E)
    ⟨U, X, hX, h₀, ha, hp, fun t v => velocity_of_add U ha (hv v) t⟩ hbound u L

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {i j : Fin 3}

/-- A common set of integral frequencies works for all matrix elements
of the given plane rotation on one primary subspace. -/
theorem turn_band (hij : i ≠ j)
    (hJ : ∀ v : prim hμ hcf.1 d, v ≠ 0 → ‖J hμ hcf d i j v‖ < d * ‖v‖)
    (u : prim hμ hcf.1 d) (F : Space μ →L[ℝ] ℝ) :
    ∃ c : ℤ → ℂ, ∀ t : ℝ, (F (turn hμ i j (t/2) u.val) : ℂ) =
      ∑ k ∈ band d, c k * Complex.exp ((k:ℂ) * t * Complex.I) := by
  have := prim_finite hμ hcf d
  exact represent (E := ↥(prim hμ hcf.1 d))
    (fun t => primTurn hμ hcf d i j (t/2)) (J hμ hcf d i j)
    (J_skew hμ hcf i j) (by intro v; rw [zero_div, primTurn_zero])
    (prim_angle_add hμ hcf hij) (prim_angle_period hμ hcf i j)
    (prim_angle_deriv hμ hcf hij) hJ u (F.toLinearMap.comp (prim hμ hcf.1 d).subtype)

theorem turn_fourier (hd : 0 < d) (u : prim hμ hcf.1 d) (F : Space μ →L[ℝ] ℝ) :
    ∃ s : Finset ℤ, (∀ k ∈ s, |(k:ℝ)| < d) ∧
      ∃ c : ℤ → ℂ, ∀ t : ℝ, (F (turn hμ 0 1 (t/2) u.val) : ℂ) =
        ∑ k ∈ s, c k * Complex.exp ((k:ℂ) * t * Complex.I) :=
  ⟨band d, fun _ h => mem_band.mp h, turn_band hμ hcf (by decide) (strict_J hμ hcf hd) u F⟩

end StressTensor.Unitarity
end
