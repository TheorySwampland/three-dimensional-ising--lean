module

public import StressTensor.IsingIII.MagneticFlow.Main
public import StressTensor.IsingIII.DoubleCone.Special.Main

/-! The ten geometric groups on the original magnetic Hilbert space.
Their action on an arbitrary joint realization is calibrated solely
on the magnetic words, with the vacuum covered by the empty word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Minkowski (openFutureCone)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {R : WightmanFamily 2} {Λ : Type*} {n : ℕ}

/-- The first seven groups give the affine motions and the last three
give the special conformal directions in the stated order. -/
theorem exists_groups (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ U : Fin 10 → OneParameterUnitaryGroup (GNS.space R),
      ∀ k, MagneticFlow.Acts R Δ k (U k) := by
  have he : ∀ k : Fin 10, ∃ U, MagneticFlow.Acts R Δ k U :=
    Fin.addCases (m := 7) (n := 3) (motive := fun k => ∃ U, MagneticFlow.Acts R Δ k U)
      (MagneticFlow.exists_group h) (DoubleCone.Special.geometric h)
  choose U hu using he
  exact ⟨U,hu⟩

/-- Calibration uses the original scalar vacuum vectors and requires
no identification of the two operator domains. -/
theorem isGeometric_of_groups {J : JointField 2 (GNS.space R) Label}
    (hJ : J.scalarVector none = GNS.vector R)
    {U : Fin 10 → OneParameterUnitaryGroup (GNS.space R)}
    (hu : ∀ k, MagneticFlow.Acts R Δ k (U k)) :
    Ward.IsGeometric J Δ (fun k => (U k).U) where
  group k := ⟨(U k).unitary_left, (U k).unitary_right, (U k).zero, (U k).add, (U k).continuous⟩
  vacuum k t := by
    have hΩ : J.vacuum.val = GNS.vacuum R := congrFun hJ []
    rw [hΩ]
    exact (hu k).1 t
  magnetic k n f hf := by
    rw [hJ]
    exact (hu k).2.1 n f hf

end StressTensor.IsingIII.WardCharge.Observable.Local
end
