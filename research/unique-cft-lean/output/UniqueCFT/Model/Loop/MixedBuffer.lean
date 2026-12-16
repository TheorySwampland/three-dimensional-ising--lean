module

public import UniqueCFT.Lattice.Planar.Mixed.Buffer
public import UniqueCFT.Model.Loop.Mixed

/-! Buffered inclusion for the completed mixed plane net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {U W V U' W' V' : Set ℂ}
    (h : PlanePartition U W V) (h' : PlanePartition U' W' V')

include h h'

theorem mixed_mono_partition (hu : U ⊆ U') (hv : V' ⊆ V) :
    mixed hμ hR U W ≤ mixed hμ hR U' W' := by
  let D := canonical (ν := ν) hμ
  rw [mixed_eq hμ hR D h.left, mixed_eq hμ hR D h'.left]
  exact represent_mono _ (D.mixed_mono_partition hμ h h' hu hv)

theorem mixed_buffer (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V')
    (hu : U ⊆ U') (hv : V' ⊆ V) (hs : Disjoint (closure U) (closure V')) :
    (mixed hμ hR V W).commutant ≤ mixed hμ hR U' W' := by
  let D := canonical (ν := ν) hμ
  rw [mixed_eq hμ hR D h.right, mixed_eq hμ hR D h'.left, represent_commutant]
  exact represent_mono _ (D.mixed_buffer hμ h h' hb hu hv hs)

omit h' in
theorem mixed_separated (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V)
    (hs : Disjoint (closure U) (closure V)) :
    (mixed hμ hR V W).commutant = mixed hμ hR U W :=
  le_antisymm (mixed_buffer hμ hR h h hb Subset.rfl Subset.rfl hs)
    (mixed_local hμ hR h)

end UniqueCFT.GNS
end
