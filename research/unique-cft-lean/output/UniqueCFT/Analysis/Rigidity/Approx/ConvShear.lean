module

public import UniqueCFT.Analysis.Rigidity.Approx.Subst
public import UniqueCFT.Analysis.Rigidity.Approx.Shear

/-! The triangular coordinate change and its inverse preserve
convergence, since each coordinate image is a polynomial vanishing
at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} [Finite σ] {f : MvPowerSeries (Option σ) ℂ}

theorem Conv.shear (m : σ → ℕ) (h : Conv f) : Conv (Approx.shear m f) := by
  rw [shear_apply]
  refine h.subst ?_ (shift_constant m)
  rintro (_|i)
  · exact Conv.X none
  exact (Conv.X (some i)).add ((Conv.X none).pow (m i+1))

theorem Conv.unshear (m : σ → ℕ) (h : Conv f) : Conv ((Approx.shear m).symm f) := by
  rw [unshear_apply]
  refine h.subst ?_ (unshift_constant m)
  rintro (_|i)
  · exact Conv.X none
  rw [unshift,sub_eq_add_neg]
  exact (Conv.X (some i)).add ((Conv.X none).pow (m i+1)).neg

end UniqueCFT.Rigidity.Approx
end
