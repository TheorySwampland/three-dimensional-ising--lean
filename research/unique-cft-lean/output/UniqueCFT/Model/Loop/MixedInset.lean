module

public import UniqueCFT.Model.Loop.MixedBuffer
public import UniqueCFT.Conformal.Planar.Mixed.Inset

/-! Exact complementary mixed algebras for a physical partition
whose quantum parts can be separated by inward homotheties. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {Δ : ℝ} {U W V : Set ℂ} {c : ℂ}

theorem mixed_inset (hs : IsScaleCovariant μ Δ) (h : PlanePartition U W V)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V) (hi : MixedInset U V c) :
    (mixed hμ hR V W).commutant = mixed hμ hR U W := by
  let D := canonical (ν := ν) hμ
  rw [mixed_eq hμ hR D h.right, mixed_eq hμ hR D h.left, represent_commutant,
    D.mixed_inset hμ hs h hb hi]

end UniqueCFT.GNS
end
