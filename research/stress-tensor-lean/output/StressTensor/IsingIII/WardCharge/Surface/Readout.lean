module

public import StressTensor.IsingIII.WardCharge.Surface.Basic
public import StressTensor.IsingIII.WardCharge.Conformal.Main

/-! A compact cutoff agreeing with a selector in a neighborhood of each
insertion computes its enclosed action. The selector itself can be
discontinuous, for example the indicator of a region. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {R : WightmanFamily 2}
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {A : Fin k → Tensor}
    {χ : RealTest} {g : Generator} {K : MixedKernel} {r ε : ℝ} {o : Point 2}

theorem enclosed_eq {a : Point 2 → ℝ} (Δ : ℝ) (K : MixedKernel) (A : Fin k → Tensor)
    (g : Generator) (hx : ∀ i, χ (x i) = a (x i)) (hy : ∀ j, χ (y j) = a (y j)) :
    Conformal.localAction Δ K x y A g χ = enclosed Δ K x y A g a := by
  simp only [Conformal.localAction, Conformal.potential, Conformal.weight,
    Conformal.spinAt, Conformal.drift, enclosed, hx, hy, add_assoc]
  rfl

theorem charge_enclosed (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hs : IsSeparated x y) (A : Fin k → Tensor) (g : Generator)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (a : Point 2 → ℝ)
    (hx : ∀ i, (χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => a (x i))
    (hy : ∀ j, (χ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] fun _ => a (y j)) :
    Integrable (integrand T.kernel x y A g χ) volume ∧
      (∫ u, integrand T.kernel x y A g χ u) = enclosed Δ T.kernel x y A g a := by
  obtain ⟨hi,hw⟩ := Conformal.ward_of_stress h hℓ hC hT hs A g hc
    (fun i => ⟨_,hx i⟩) (fun j => ⟨_,hy j⟩)
  exact ⟨hi, hw.trans (enclosed_eq Δ T.kernel A g
    (fun i => (hx i).eq_of_nhds) (fun j => (hy j).eq_of_nhds))⟩

end StressTensor.IsingIII.WardCharge.Surface
end
