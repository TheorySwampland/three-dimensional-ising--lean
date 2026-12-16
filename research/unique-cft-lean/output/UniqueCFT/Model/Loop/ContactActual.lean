module

public import UniqueCFT.Model.Loop.ContactRegular
public import UniqueCFT.Lattice.Loop.ContactBridge

/-! The geometric construction of all nine bridges supplies the uniform
integrable bound on every extracted sequence of good radii. Only the
transfer of the corresponding individual cuts enters the endpoint
comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Real Set Entropy Entropy.Sweep.ArcLoop
open Entropy.Sweep.Inner.Saturation Entropy.Pulse GNS.Spectrum Selection
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t u : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P : AngularProfile}
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : AngularProbe P Ξ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem contact_radii (hl : Q.localRadii) (hα : 0 < α) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν (t ∘ ψ) (GNS.unitContact hμ hR) r) ∧
      Q.contactBound ν (t ∘ ψ) :=
  h.contact_uniform hl hα track_bridges

theorem contact_difference_of_cuts (k : FixedArmLimit hμ hR α u)
    (hl : Q.localRadii) (hα : 0 < α) (d : LoopData P (planeEntropy ν) (log 2))
    (he : ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν v (GNS.unitContact hμ hR) r) →
      Q.contactCuts hμ hR v) :
    Tendsto (fun n => (Q.column d (t n)).contact - (Q.column d (u n)).contact) atTop (𝓝 0) :=
  h.contact_difference_of_radii k hl hα track_bridges d he

theorem contact_difference_of_regular (k : FixedArmLimit hμ hR α u)
    (hl : Q.localRadii) (hα : 0 < α) (d : LoopData P (planeEntropy ν) (log 2))
    (he : ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν v (GNS.unitContact hμ hR) r) →
      ∃ Z : Set ℝ, Z.Countable ∧ ∀ R' r : ℝ, R' ∈ Icc (1/4 : ℝ) 6 →
        r ∈ Icc (1/4 : ℝ) 6 → r ≤ 2*R' → r/(R'+r) ∈ Ioo 0 (2/3) → r/(R'+r) ∉ Z →
        ContactCuts (planeEntropy ν) (exp ∘ v) (GNS.vacuum R)
          (planeNet (completedGround hμ hR).net) R' r) :
    Tendsto (fun n => (Q.column d (t n)).contact - (Q.column d (u n)).contact) atTop (𝓝 0) := by
  apply h.contact_difference_of_cuts k hl hα d
  intro v hv hr
  obtain ⟨Z,hZ,ht⟩ := he v hv hr
  exact AngularProbe.contactCuts.of_regular hl hZ ht

end UniqueCFT.FixedArmLimit
end
