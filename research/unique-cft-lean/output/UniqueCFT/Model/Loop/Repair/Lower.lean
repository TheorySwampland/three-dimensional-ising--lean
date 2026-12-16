module

public import UniqueCFT.Selection.Loop.Repair.Domination
public import UniqueCFT.Model.Loop.Arm

/-! The lattice limit is taken before shrinking the repair opening.
Extract a common set of radii on each potentially bad subsequence
and test the lower contact there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Filter MeasureTheory Real Entropy Entropy.Sweep Entropy.Sweep.Inner.Saturation
open GNS.Spectrum Selection Selection.Loop.Lower
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {P : AngularProfile}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω} {b : RepairAperture P}

theorem lower_of_slice (h : FixedArmLimit hμ hR P.α t) (hα : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Tight)
    (hu : ∀ᶠ i in atTop, ∀ v, FixedArmLimit hμ hR P.α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
        Selection.Loop.Lower.Bounded (planeEntropy ν) b i v)
    (hl : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ v, FixedArmLimit hμ hR P.α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
        Selection.Loop.Lower.Small (planeEntropy ν) b i v ε) :
    VanishingMajorant iteratedTail (Q.law t) (Q.lowerPrice d b t) := by
  apply vanishing_subsequence d hQ
  intro ε he
  filter_upwards [hu,hl ε he] with i hi hi' φ hφ
  obtain ⟨ψ,hψ,hr⟩ := (h.subsequence hφ).extract hα
  have hv := (h.subsequence hφ).subsequence hψ
  exact ⟨ψ,hi _ hv hr,hi' _ hv hr⟩

theorem lower_of_uniform (h : FixedArmLimit hμ hR P.α t) (hα : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Tight)
    (hl : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ v, FixedArmLimit hμ hR P.α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
        ∀ᶠ n in atTop, ∀ β ∈ Icc (P.scale i/4) (P.scale i), ∀ T ∈ Icc (4:ℝ) 8,
          slice (planeEntropy ν) (exp (v n)) (b.angle i) β T ≤ ENNReal.ofReal ε) :
    VanishingMajorant iteratedTail (Q.law t) (Q.lowerPrice d b t) := by
  apply vanishing_subsequence d hQ
  intro ε he
  filter_upwards [hl ε he] with i hi φ hφ
  obtain ⟨ψ,hψ,hr⟩ := (h.subsequence hφ).extract hα
  have hv := (h.subsequence hφ).subsequence hψ
  exact ⟨ψ,Uniform.both (hi _ hv hr)⟩

end UniqueCFT.FixedArmLimit
end
