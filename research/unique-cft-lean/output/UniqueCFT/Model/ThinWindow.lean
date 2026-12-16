module

public import UniqueCFT.Model.IsolatedRadius
public import UniqueCFT.Entropy.Isolated.Bound
public import UniqueCFT.Entropy.Pulse.ThinWindow

/-!
# A common shallow-window estimate at a balanced tangent

One point in a fixed open interval of radii suffices. On its entire
geometric orbit the quantitative cap estimate holds. The resulting
estimate applies to all fixed windows and all depths tending to zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Entropy.Isolated Entropy.Pulse
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

theorem BalancedTangent.thinControl (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (ha : α < 1/2) {C : ℝ}
    (hb : ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), BoundAt Ω M (radiusFee ν t C) R) :
    ThinControl Ω M := by
  obtain ⟨R,hR,hw⟩ := exists_cap_radius one_pos one_lt_two ((h.summable_cap hα ha C).and hb)
  have hs : ∀ L, Summable (stepCost R L (radiusFee ν t C)) := by
    simpa only [pow_zero,one_mul] using (hw 0).1.2
  refine ⟨R,radiusFee ν t C,?_⟩
  intro L m hm hl
  exact ⟨one_pos.trans hR.1,hm,hl,hs L,fun n _ he hr hx => (hw n).2 hm hl he hr hx⟩

end UniqueCFT
end
