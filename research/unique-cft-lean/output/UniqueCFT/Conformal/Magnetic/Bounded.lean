module

public import UniqueCFT.Entropy.WordConjugation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Bounded local approximations to a skew-generator reading.
Both the operators and the small positive width are chosen on the
actual Hilbert space, with a common vacuum and normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Entropy.PulseWord.Algebra Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A centered self-adjoint local operator family approximates the
prescribed vector family in norm on the vacuum. -/
def BoundedDerivative (Ω : E) (M : ℝ → VonNeumannAlgebra E)
    (g : ℝ → ℝ) (Y : ℝ → E) (ε : ℝ) : Prop :=
  ∃ B : ℝ → E →L[ℂ] E, ∃ C : ℝ, 0 < C ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0, B h ∈ M h ∧ IsSelfAdjoint (B h) ∧ ⟪Ω, B h Ω⟫_ℂ = 0 ∧
      ‖B h‖ ≤ C * g h * h ^ (-ε) * (1 + |Real.log h|)) ∧
    Tendsto (fun h => B h Ω - Y h) (𝓝[>] 0) (𝓝 0)

/-- The real version used to obtain a real dilation exponent. -/
def RealBoundedDerivative (Ω : E) (M : ℝ → VonNeumannAlgebra E)
    (g : ℝ → ℝ) (Y : ℝ → E) (ε : ℝ) (J : Conjugation E) : Prop :=
  ∃ B : ℝ → E →L[ℂ] E, ∃ C : ℝ, 0 < C ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0, B h ∈ M h ∧ IsSelfAdjoint (B h) ∧ ⟪Ω, B h Ω⟫_ℂ = 0 ∧
      ‖B h‖ ≤ C * g h * h ^ (-ε) * (1 + |Real.log h|) ∧ J.act (B h Ω) = B h Ω) ∧
    Tendsto (fun h => B h Ω - Y h) (𝓝[>] 0) (𝓝 0)

theorem RealBoundedDerivative.forget {Ω : E} {M : ℝ → VonNeumannAlgebra E}
    {g : ℝ → ℝ} {Y : ℝ → E} {ε : ℝ} {J : Conjugation E}
    (h : RealBoundedDerivative Ω M g Y ε J) : BoundedDerivative Ω M g Y ε := by
  obtain ⟨B,C,hc,hw,ht⟩ := h
  refine ⟨B,C,hc,?_,ht⟩
  filter_upwards [hw] with t hh
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩

end UniqueCFT.Magnetic
end
