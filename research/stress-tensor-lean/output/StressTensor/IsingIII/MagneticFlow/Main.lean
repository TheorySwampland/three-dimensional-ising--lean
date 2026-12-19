module

public import StressTensor.IsingIII.MagneticFlow.Translation
public import StressTensor.IsingIII.MagneticFlow.Dilation
public import StressTensor.IsingIII.MagneticFlow.Boost
public import StressTensor.IsingIII.MagneticFlow.Rotation

/-! # The seven global motions of the magnetic field -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.WardCharge.Observable.Local (LocalOrbits)
open StressTensor.IsingIII.FieldIdentity (LocalWord)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open scoped ContDiff
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {k : Fin 10}

/-- The seven global magnetic flows, indexed in the order used by the
real-time Ward identity. All group actions refer to one fixed original
GNS realization. -/
theorem exists_group (h : IsMagneticCFTLimit ν z μ R Δ) (i : Fin 7) :
    ∃ U : OneParameterUnitaryGroup (GNS.space R),
      (∀ t, U.U t (GNS.vacuum R) = GNS.vacuum R) ∧
      (∀ (n : ℕ) (f : Fin n → RealTest), (∀ j, HasCompactSupport ⇑(f j)) →
        ∃ d : Fin n → RealTest,
          (∀ j x, d j x = (Δ - 3) * Ward.weight (Fin.castAdd 3 i) x * f j x -
            fderiv ℝ (f j) x (Ward.velocity (Fin.castAdd 3 i) x)) ∧
          HasDerivAt (fun t => U.U t (GNS.vector R (List.ofFn f)))
            (∑ j, GNS.vector R (List.ofFn (Function.update f j (d j)))) 0) ∧
      ∀ O : Set (Point 2), IsOpen O → O.Nonempty → LocalOrbits U O := by
  change ∃ U, Acts R Δ (i.castAdd 3) U
  fin_cases i
  · exact ⟨_,translation R Δ 0⟩
  · exact ⟨_,translation R Δ 1⟩
  · exact ⟨_,translation R Δ 2⟩
  · exact ⟨_,boosts R Δ 0⟩
  · exact ⟨_,boosts R Δ 1⟩
  · exact ⟨_,rotation R Δ⟩
  · exact ⟨_,dilation h.2.1.reconstruction h.2.2.1.1⟩

end StressTensor.IsingIII.MagneticFlow
