module

public import UniqueCFT.Analysis.Rigidity.Approx.OneVariable
public import UniqueCFT.Analysis.Rigidity.Approx.ConvRename

/-! Convergent coefficients make a polynomial in the distinguished
coordinate into a convergent series in all variables jointly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} [Finite σ]

theorem Conv.fromPoly {p : Polynomial (MvPowerSeries σ ℂ)}
    (h : ∀ j, Conv (p.coeff j)) : Conv (Approx.fromPoly p) := by
  rw [fromPoly_eq_eval₂,Polynomial.eval₂_eq_sum,Polynomial.sum]
  exact Conv.sum _ fun j _ => ((h j).rename some).mul ((Conv.X none).pow j)

end UniqueCFT.Rigidity.Approx
end
