module

public import UniqueCFT.Analysis.Rigidity.Arc.Coordinate
public import UniqueCFT.Analysis.Rigidity.Approx.Taylor

/-! Coordinate Taylor series for the residual and all of its Jacobian
entries. Only the finite jet tests need a matrix chosen anew at each
order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPowerSeries Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def scalar (f : (ι → ℝ) → ℝ) : MvPowerSeries ι ℂ :=
  MvPowerSeries.map (algebraMap ℝ ℂ) (Approx.taylor (Approx.series f))

theorem scalar_zero (f : (ι → ℝ) → ℝ) : constantCoeff (scalar f) = (f 0 : ℂ) := by
  rw [scalar,constantCoeff_map,Approx.constantCoeff_taylor_series]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) (F : E → E) (B : E →L[ℝ] E →L[ℝ] ℝ)

def PairingTest : Prop :=
  ∀ N : ℕ, ∃ g : ι → ι → MvPowerSeries ι ℂ,
    (∀ i j, constantCoeff (g i j) = (B (b j) (b i) : ℂ)) ∧
    ∀ n ≤ N, ∀ ψ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n,
      IsLocalHom ψ → (∀ i, ψ (scalar (residual b F i)) = 0) →
      ∀ i j, ψ ((∑ l, g i l * scalar (column b F l j)) -
        ∑ l, g j l * scalar (column b F l i)) = 0

end UniqueCFT.Rigidity.Arc
end
