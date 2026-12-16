module

public import UniqueCFT.Conformal.Radial.Ball

/-! Local linear functionals used to test one insertion in a
periodic array. On small balls the value factors through the actual
sphere projection. On each bounded window it has a continuous linear
extension on the real field L² space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Coupling QFTInfra.Foundation Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

structure LocalFunctional (μ : FieldLaw) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ) where
  value : Ambient μ → F
  project : ∀ (c : Point 2) (r : ℝ), 0 < r → r ≤ ρ → ∀ x ∈ localSpace μ (insideAt c r),
    value x = value ((sphereAt μ c r).starProjection x)
  bounded : ∀ R : ℝ, ∃ T : Ambient μ →L[ℝ] F, ∀ x ∈ localSpace μ (inside R), value x = T x

namespace LocalFunctional

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : FieldLaw} {ρ : ℝ} (h : LocalFunctional μ F ρ)
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

def Periodic (hμ : IsSubsequentialScalingLimit ν p a μ) :=
  ∀ (v : Fin 3 → ℤ) (r : ℝ), ∀ x ∈ localSpace μ (inside r),
    h.value (shiftLp hμ (fun i => (v i : ℝ)) x) = h.value x

theorem extension (c : Point 2) (r : ℝ) :
    ∃ T : Ambient μ →L[ℝ] F, ∀ x ∈ localSpace μ (insideAt c r), h.value x = T x := by
  obtain ⟨T,hT⟩ := h.bounded (r+radius c)
  exact ⟨T,fun x hx => hT x (localSpace_mono μ (insideAt_contained c r) hx)⟩

end LocalFunctional
end UniqueCFT.Radial
end
