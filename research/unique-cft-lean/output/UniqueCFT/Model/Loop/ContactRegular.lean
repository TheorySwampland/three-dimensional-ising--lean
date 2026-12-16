module

public import UniqueCFT.Model.Loop.ContactUniform

/-! Any countable exceptional set of relative widths is invisible to
the common law. It may be chosen after selecting the good radii and the
limiting field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Real Set MeasureTheory Entropy Entropy.Sweep.ArcLoop Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P : AngularProfile}
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : AngularProbe P Ξ} {Z : Set ℝ}

theorem contactCuts.of_regular (hl : Q.localRadii) (hZ : Z.Countable)
    (ht : ∀ R' r : ℝ, R' ∈ Icc (1/4 : ℝ) 6 → r ∈ Icc (1/4 : ℝ) 6 → r ≤ 2*R' →
      r/(R'+r) ∈ Ioo 0 (2/3) → r/(R'+r) ∉ Z →
      ContactCuts (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) R' r) :
    Q.contactCuts hμ hR t := by
  filter_upwards [hl.ae_width hZ] with z hz
  exact ht _ _ (Ioo_subset_Icc_self hz.2.2.1) (Ioo_subset_Icc_self hz.2.2.2)
    (cap_small 0 z) hz.1 hz.2.1

end UniqueCFT.Selection.AngularProbe
end
