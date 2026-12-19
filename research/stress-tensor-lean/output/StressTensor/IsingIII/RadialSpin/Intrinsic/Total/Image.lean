module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Image
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
public import StressTensor.IsingIII.OPE.Buffered.Extension

/-! Specialization of open-set totality to chart images of the exterior
boxes. The index family includes the vacuum configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z η R Δ)

#check @kjBox_ordered
#check @isOpen_kjBox
#check @kjBox_nonempty
#check @UniqueCFT.GNS.Spectrum.Wick.Total
#check @OPE.Buffered.vector_right_eq

theorem separates_of_open
    (hopen : ∀ V : (n : ℕ) → Set (Config 2 n), (∀ n, IsOpen (V n)) →
      (∀ n, (V n).Nonempty) → (∀ n Z, Z ∈ V n → OPE.Buffered.Magnetic.Ordered Z) →
      UniqueCFT.GNS.Spectrum.Wick.Total (fun i : Σ n, ↥(V n) =>
        OPE.Buffered.Magnetic.vector h i.2.val))
    (x : UniqueCFT.GNS.space R)
    (hx : ∀ {n : ℕ} {Y : Config 2 n}, Y ∈ box n →
      OPE.Buffered.Magnetic.Ordered (fun i => DoubleCone.k (UniqueCFT.Kelvin.inv (Y i))) →
      ⟪OPE.Buffered.Magnetic.vector h (fun i => DoubleCone.k (UniqueCFT.Kelvin.inv (Y i))),
        x⟫_ℂ = 0) : x = 0 := by
  have hd := hopen kjBox isOpen_kjBox kjBox_nonempty (fun _ _ hZ => kjBox_ordered hZ)
  refine OPE.Buffered.vector_right_eq hd ?_
  rintro ⟨n, Z, hZ⟩
  have hk : OPE.Buffered.Magnetic.Ordered Z := kjBox_ordered hZ
  obtain ⟨Y, hY, rfl⟩ := hZ
  rw [inner_zero_right]
  exact hx hY hk

set_option pp.proofs true in
#check @separates_of_open
#print axioms separates_of_open

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
