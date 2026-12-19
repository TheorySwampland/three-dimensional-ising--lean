module

public import UniqueCFT.Field.Spectrum.Gram

/-! Unitary transport on a total family. Gram equality handles the
possible linear dependencies among the vectors, including null words. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Unitary

open UniqueCFT.GNS.Spectrum.Wick
open scoped InnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {v : ι → E} {w : ι → F}

/-- Matching a total family determines a unitary on the whole space. -/
theorem ext_of_total (hv : Total v) {U V : E ≃ₗᵢ[ℂ] F}
    (he : ∀ i, U (v i) = V (v i)) : U = V := by
  have h : U.toContinuousLinearEquiv.toContinuousLinearMap =
      V.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hv
    rintro _ ⟨i, rfl⟩
    exact he i
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun h x

/-- The canonical extension of the Gram isometry is the only unitary
that transports all the prescribed vectors. -/
theorem exists_unique [CompleteSpace E] [CompleteSpace F]
    (hv : Total v) (hw : Total w) (h : SameGram v w) :
    ∃! V : E ≃ₗᵢ[ℂ] F, ∀ i, V (v i) = w i :=
  ⟨h.unitary hv hw, h.unitary_apply hv hw, fun _ hU =>
    ext_of_total hv fun i => (hU i).trans (h.unitary_apply hv hw i).symm⟩

/-- The additional vector need only have the indicated matrix elements
against the family. -/
theorem map_of_inner (hw : Total w) {V : E ≃ₗᵢ[ℂ] F} (hV : ∀ i, V (v i) = w i)
    {x : E} {y : F} (he : ∀ i, ⟪w i, y⟫_ℂ = ⟪v i, x⟫_ℂ) : V x = y := by
  have h : (innerSL ℂ).flip (V x) = (innerSL ℂ).flip y := by
    apply ContinuousLinearMap.ext_on hw
    rintro _ ⟨i, rfl⟩
    change ⟪w i, V x⟫_ℂ = ⟪w i, y⟫_ℂ
    rw [he, ← hV, V.inner_map_map]
  exact ext_inner_left ℂ fun z => DFunLike.congr_fun h z

/-- A common grading, in particular the parity sign on each word, is
preserved by the transport. -/
theorem commute {w : ι → E} (hv : Total v) {V : E ≃ₗᵢ[ℂ] E} (hV : ∀ i, V (v i) = w i)
    (Γ : E ≃ₗᵢ[ℂ] E) (ε : ι → ℂ) (h₁ : ∀ i, Γ (v i) = ε i • v i)
    (h₂ : ∀ i, Γ (w i) = ε i • w i) (x : E) : V (Γ x) = Γ (V x) := by
  have he : Γ.trans V = V.trans Γ := by
    apply ext_of_total hv
    intro i
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      h₁, map_smul, hV, h₂]
  exact DFunLike.congr_fun he x

end StressTensor.IsingIII.DoubleCone.Unitary
end
