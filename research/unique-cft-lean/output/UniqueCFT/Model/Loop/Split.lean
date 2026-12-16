module

public import UniqueCFT.Model.Loop.Seam
public import UniqueCFT.Lattice.Curve.Split

/-! Extracting a two-sided subcontact from a recovered finite contact.
Only the initial condition and the two conditions obtained by adding
one of the retained arms need duality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real Set

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {B U V X Y A : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem split_right (hw : Curve.Windows B V A)
    (ht : Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B V A)
    (hu : IsOpen U) (hi : U ⊆ A) (hc : Narrow.CurveCover (frontier U))
    (hb : Curve.Exact (planeNet (completedGround hμ hR).net) B)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ U)) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B V U ∧
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (B ∪ U) V (A \ closure U) := by
  exact ht.split (GNS.vacuum_information R).unit (GNS.completed_local hμ hR)
    (GNS.completed_cover hμ hR _) (planeEntropy_submodular ν) (fun _ => exp_pos _) hw hu hi
    (hw.right.sdiff isClosed_closure) sdiff_subset
    (disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (subset_closure h₁))
    (GNS.split_curve hμ hR hw.right hu hi hc) (Curve.ae_split hi hc).symm
    (h.curve_lower_of_exact (hw.first hu hi) hb) (h.curve_lower_of_exact (hw.rest hu hi) he)

theorem subcontact (hw : Curve.Windows B X Y)
    (ht : Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B X Y)
    (hu : IsOpen U) (hv : IsOpen V) (hi : U ⊆ X) (hj : V ⊆ Y)
    (hc : Narrow.CurveCover (frontier U)) (hd : Narrow.CurveCover (frontier V))
    (hb : Curve.Exact (planeNet (completedGround hμ hR).net) B)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ U))
    (hf : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ V)) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  have hΩ := (GNS.vacuum_information R).unit
  have hm := GNS.completed_local hμ hR
  have h₁ := (h.split_right hw.symm (ht.symm hΩ hm hw) hu hi hc hb he).1
  have h₂ := hw.symm.first hu hi
  exact (h.split_right h₂.symm (h₁.symm hΩ hm h₂) hv hj hd hb hf).1

end UniqueCFT.FixedArmLimit
end
