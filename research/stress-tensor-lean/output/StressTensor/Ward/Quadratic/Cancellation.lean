module

public import StressTensor.Ward.Quadratic.Assembly
public import StressTensor.Ward.Remainder.Main
import Mathlib.Tactic.Linarith

/-! Cancellation of all five channels outside the symmetric traceless
shear, in one common observation domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open QFTInfra.WightmanAxiom QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Contact (TestBound)
open StressTensor.Affine.Locality (RawLocal)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {m : ℕ} {f : Fin m → RealTest} {v : Fin 3 → RealTest}
    {Δ : ℝ}

theorem cancellation (h : IsMagneticCFTLimit ν z μ W Δ) (hraw : RawLocal ν 1 1)
    (hf : IsCompactFamily f) (_hv : IsCompactFamily v) (R M : ℝ)
    (hw : TestBound (project (strain v)) f R M) (hR : 16 ≤ R) (hs : Supported (2*R) v) :
    Cancellation ν z Δ (2*R) f v := by
  have hR' : 16 ≤ 2 * R := by linarith
  exact assemble h (by linarith only [hw.radius]) (Remainder.quadratic h hraw hf hR' hs)
    (Remainder.remainder h hraw hf hR' hs)

theorem eventual_cancellation (h : IsMagneticCFTLimit ν z μ W Δ) (hraw : RawLocal ν 1 1)
    (hf : IsCompactFamily f) (hv : IsCompactFamily v) :
    ∃ r M : ℝ, ∀ R, r ≤ R → 16 ≤ R ∧ TestBound (project (strain v)) f R M ∧
      Cancellation ν z Δ (2*R) f v := by
  obtain ⟨r,M,hr⟩ := test_box hf hv
  refine ⟨r,M,fun R hR => ?_⟩
  obtain ⟨h₁,hw,hs⟩ := hr R hR
  exact ⟨h₁,hw,cancellation h hraw hf hv R M hw h₁ hs⟩

theorem exists_cancellation (h : IsMagneticCFTLimit ν z μ W Δ) (hraw : RawLocal ν 1 1)
    (hf : IsCompactFamily f) (hv : IsCompactFamily v) :
    ∃ R M : ℝ, 1 ≤ R ∧ TestBound (project (strain v)) f R M ∧
      Cancellation ν z Δ (2*R) f v := by
  obtain ⟨r,M,hr⟩ := eventual_cancellation h hraw hf hv
  obtain ⟨h₁,hw,hc⟩ := hr r le_rfl
  exact ⟨r,M,by linarith,hw,hc⟩

end StressTensor.Ward.Quadratic
end
