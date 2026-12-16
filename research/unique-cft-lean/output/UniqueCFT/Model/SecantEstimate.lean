module

public import UniqueCFT.Model.SecantPrice

/-! All three estimates from one family of positive-length secants
in the original physical plane, transported by the same unitary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Filter Set Real MeasureTheory Entropy Entropy.Isolated Entropy.Planar Entropy.Pulse Spectrum
open Selection Selection.FiniteArm
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {R : WightmanFamily 2} {t : ℕ → ℝ} {g : ℝ → ℝ} {α y : ℝ}

theorem estimates_of_secant (hμ : IsSubsequentialScalingLimit ν p (fun n => exp (-t n)) μ)
    (hR : IsWightmanReconstruction μ R) (ht : Tendsto t atTop atTop)
    (hb : Budget α y g) (ha : α < 1/2) (hf : ∀ᵐ s, SecantBound ν t s (g s)) :
    let M := planeNet (completedGround hμ hR).net
    let Ω := GNS.vacuum R
    IsolatedCost Ω M ∧ ThinControl Ω M ∧ ∃ F : ℝ → ℝ, (∀ s, 0 ≤ F s) ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), DyadicSummable F r) ∧
      ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), FixedBoundAt Ω M (F (log r)) r := by
  let D := canonical (ν := ν) hμ
  obtain ⟨C,hc⟩ := Isolated.exists_strip_constant ν
  have h := hb.overhead hc.1
  have hi := reconstructed_isolated_ae hμ hR D
    (isolated_of_secant hμ D ht hb ha hc hf)
  exact ⟨isolatedCost_of_ae hi,h.secant_thin ha hi,_,(h.price ha).nonneg,
    (h.price ha).dyadic_radii (by linarith),h.secant_fixed ha hi⟩

end UniqueCFT.GNS
end
