module

public import UniqueCFT.Model.Loop.Seam

/-! Passing exact duality from a filled open window to the original
one with its rectifiable seams omitted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {A T : Set ℂ}

theorem curve_fill (ho : IsOpen A) (ht : IsOpen T) (hi : A ⊆ T)
    (hc : Narrow.CurveCover (T \ A)) :
    planeNet (completedGround hμ hR).net T = planeNet (completedGround hμ hR).net A := by
  have h := curve_join hμ hR ht ho ho hi hi (by rwa [union_self])
  rw [h]
  exact le_antisymm (PulseWord.Algebra.join_le.mpr ⟨le_rfl,le_rfl⟩) (le_join_left _ _)

theorem exact_fill (ho : IsOpen A) (ht : IsOpen T) (hi : A ⊆ T)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) T)
    (hc : Narrow.CurveCover (T \ A)) :
    Curve.Exact (planeNet (completedGround hμ hR).net) A :=
  ((anti ((completed_local hμ hR).isotone (compl_subset_compl.mpr
    (closure_mono hi)))).trans he).trans_eq (curve_fill hμ hR ho ht hi hc)

end UniqueCFT.GNS
end
