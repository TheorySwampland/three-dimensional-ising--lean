module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Dilation.Joint
public import UniqueCFT.Conformal.Spectrum.Actual
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Dilation.Frequency

/-! Dilation on ordered Euclidean words in the reconstructed space.
The scalar weight belongs to the magnetic field, while each window
transforms as an ordinary density. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ r : ℝ} {n : ℕ}

/-- The dilation of a Wick word follows from joint covariance by choosing
a matching joint test and transporting that same representative. -/
theorem dilation_pair_word (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    {E : Wick.Euclidean 2} (P : Wick.Pair E R) (hr : 0 < r) (u : OrderedTest n) :
    Diamond.dilationUnitary hR hs r (P.word u) =
      ((r^Δ)^n) • P.word (pushWord hr u) := by
  obtain ⟨φ,hφ⟩ := Wick.matches_exists (Wick.orderedSource u)
  have he := dilation_joint hR hs P hr φ
  rw [P.joint_eq_ket hφ, P.joint_eq_ket (matches_pushWord hr hφ)] at he
  exact he

/-- In the original magnetic units a degree-`n` Euclidean word acquires
`n` factors of `r^Δ`. This includes the empty word. -/
theorem dilation_word (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r) (u : OrderedTest n) :
    Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r
        ((Wick.actualPair h.2.1.reconstruction).word u) =
      ((r^Δ)^n) • (Wick.actualPair h.2.1.reconstruction).word (pushWord hr u) :=
  dilation_pair_word h.2.1.reconstruction h.2.2.1.1
    (Wick.actualPair h.2.1.reconstruction) hr u

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
