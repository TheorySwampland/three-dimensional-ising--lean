module

public import UniqueCFT.Conformal.Modular.Tomita
public import UniqueCFT.Entropy.WordModular

/-! The canonical modular conjugation supplies the commutant transport
needed for the finite matrix approximation of the pulse algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem modular (Ω : H) : Modular Ω := by
  intro X h h'
  exact ⟨_, UniqueCFT.Modular.conjugation_image (M := X) (Ω := Ω) h h'⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
