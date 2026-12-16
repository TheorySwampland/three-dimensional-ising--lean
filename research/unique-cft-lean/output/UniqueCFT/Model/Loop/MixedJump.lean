module

public import UniqueCFT.Model.Loop.MixedBuffer
public import UniqueCFT.Conformal.Planar.Mixed.Jump

/-! Countable exceptional cuts on the reconstructed mixed plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {U W V : ℝ → Set ℂ} {l r : ℝ}

theorem countable_mixed_exception (hlr : l < r)
    (h : ∀ t ∈ Icc l r, PlanePartition (U t) (W t) (V t))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      (Bornology.IsBounded (U s) ∨ Bornology.IsBounded (V t)) ∧
      U s ⊆ U t ∧ V t ⊆ V s ∧ Disjoint (closure (U s)) (closure (V t))) :
    {s ∈ Ioo l r | (mixed hμ hR (V s) (W s)).commutant ≠ mixed hμ hR (U s) (W s)}.Countable := by
  let D := canonical (ν := ν) hμ
  apply (D.countable_mixed_exception hμ hlr h hm).mono
  rintro s ⟨hs,he⟩
  refine ⟨hs,fun hE => he ?_⟩
  have hp := h s (Ioo_subset_Icc_self hs)
  rw [mixed_eq hμ hR D hp.right, mixed_eq hμ hR D hp.left, represent_commutant, hE]

end UniqueCFT.GNS
end
