module

public import UniqueCFT.Entropy.TypeI.Transport

/-! Local splitting only depends on the open windows of a plane net.
The same intermediate factors can be used after a common unitary
identification of the ambient Hilbert spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Planar Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M M' : Set ℂ → VonNeumannAlgebra H}

theorem LocalSplit.congr (h : LocalSplit M) (he : ∀ U, IsOpen U → M U = M' U) :
    LocalSplit M' := by
  intro U V ho hi
  rw [← he _ hi.isOpen,← he _ ho]
  exact h ho hi

theorem LocalSplit.move (h : LocalSplit M) (e : H ≃ₗᵢ[ℂ] K) :
    LocalSplit (represent e ∘ M) := by
  intro U V ho hi
  obtain ⟨s⟩ := h ho hi
  exact ⟨s.move e⟩

theorem LocalSplit.identify (h : LocalSplit M) (e : H ≃ₗᵢ[ℂ] K)
    {N : Set ℂ → VonNeumannAlgebra K}
    (he : ∀ U, IsOpen U → N U = represent e (M U)) : LocalSplit N :=
  LocalSplit.congr (h.move e) fun U ho => (he U ho).symm

end UniqueCFT.Entropy.TypeI
end
