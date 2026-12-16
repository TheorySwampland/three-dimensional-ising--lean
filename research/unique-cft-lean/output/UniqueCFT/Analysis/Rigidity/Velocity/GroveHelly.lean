module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveSample
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveSeparate

/-! A failed ball test has a finite certificate with at most one
more child than the ambient dimension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : ℕ} {u : E} {ρ : ℝ} {g : ι → E} {a : ι → ℝ}

theorem certificate (hb : Module.finrank ℝ E + 1 ≤ B) (hr : 0 ≤ ρ)
    (h : ¬∃ w, ‖u-w‖ ≤ ρ ∧ ∀ i,0 ≤ ⟪g i,w⟫ + a i) :
    ∃ (b : Fin B → ι) (t : Fin B → ℝ), (∀ i,0 ≤ t i) ∧
      (∑ i,t i*(⟪g (b i),u⟫+a (b i)))+ρ*‖∑ i,t i • g (b i)‖ < 0 := by
  obtain ⟨b,hb⟩ := extract hb hr h
  exact ⟨b,separate (g := g ∘ b) (a := a ∘ b) hr hb⟩

end UniqueCFT.Rigidity.Velocity.Grove
end
