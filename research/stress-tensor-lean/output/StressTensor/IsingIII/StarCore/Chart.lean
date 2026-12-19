module

public import StressTensor.IsingIII.StarCore.Wedge
public import StressTensor.IsingIII.StarCore.Transport.Main
public import StressTensor.IsingIII.DoubleCone.Closure

/-! Transfer the magnetic core along the physical chart. The same
unitary fixes the vacuum, carries the original local algebra, and
pulls a wedge word and its reversal back to one cone word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ComplexConjugate InnerProductSpace
open DoubleCone

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- Only a one-sided inclusion of magnetic algebras and paired preimages
of real wedge words are needed for this implication. -/
theorem core_of_wedge_chart (h : IsMagneticCFTLimit ν z μ R Δ) {O : Set (Point 2)}
    (V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R)
    (hv : V (GNS.vacuum R) = GNS.vacuum R)
    (hm : Geometry.Wedge.conjugate V (Edge.localAlg R O) ≤ Modular.Bisognano.right R)
    (hp : ∀ u, FieldIdentity.LocalWord wedge u → ∃ v, FieldIdentity.LocalWord O v ∧
      V (GNS.vector R v) = GNS.vector R u ∧
      V (GNS.vector R v.reverse) = GNS.vector R u.reverse) : HasPairCore R O :=
  (wedge_core h).pullback V hv (by rw [wedge_alg]; exact hm) hp

/-- Action on local magnetic words suffices. The graph cores for the
magnetic letters identify the conjugated algebra on the original domain. -/
theorem cone_core_of_words (h : IsMagneticCFTLimit ν z μ R Δ)
    {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R} (hv : ActsOnWords Δ V) :
    HasPairCore R cone :=
  (wedge_core h).pullback V hv.vacuum (hv.original_algebra h).le
    (fun _ hu => hv.pullback_pair hu)

end StressTensor.IsingIII.StarCore
end
