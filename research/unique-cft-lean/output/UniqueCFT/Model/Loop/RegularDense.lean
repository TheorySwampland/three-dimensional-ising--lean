module

public import UniqueCFT.Model.Loop.Regular

/-! Recovery on the original magnetic sequence. An individual
decomposition may use a radius chosen after the subsequence and
after removing a countable set of geometrically exceptional radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Sweep.Inner.Saturation
open Entropy.Pulse GNS.Spectrum Set Narrow Real Filter MeasureTheory
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α l r : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {B U V : Set ℂ}
    (h : FixedArmLimit hμ hR α t) (hα : 0 < α)

include h hα

theorem transfer_of_good
    (ht : ∀ τ : ℕ → ℝ, FixedArmLimit hμ hR α τ →
      (∀ᵐ ρ ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν τ (GNS.unitContact hμ hR) ρ) →
      Transfers (planeEntropy ν) (exp ∘ τ) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) B U V) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  obtain ⟨φ,hφ,hg⟩ := h.extract hα
  refine ⟨(ht _ (h.subsequence hφ) hg).1,?_⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨θ,_,hm⟩ := strictMono_subseq_of_tendsto_atTop hf
  obtain ⟨ψ,hψ,ha⟩ := (h.subsequence hm).extract hα
  exact ⟨θ ∘ ψ,(ht _ (h.subsequence (hm.comp hψ)) ha).2⟩

variable (hw : Windows B U V) (hb : CurveCover (frontier B)) (hu : CurveCover (frontier U))
    (hv : CurveCover (frontier V))
    (he : ExactUnions (planeNet (completedGround hμ hR).net) B U V)

include hw hb hu hv he

theorem regular_ae
    (hd : ∀ allowed : ℝ → Prop, (∀ᵐ ρ ∂volume.restrict (Ioi (0:ℝ)), allowed ρ) →
      RegularBridge allowed (Gate.Admitted (planeNet (completedGround hμ hR).net)
        (GNS.diagonal hμ hR)) B U V) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V :=
  h.transfer_of_good hα fun _ hτ hg => hτ.regular_transfer hα hw hb hu hv he (hd _ hg)

theorem regular_dense (hl : 0 < l) (hlr : l < r)
    (hd : ∀ allowed : ℝ → Prop, ∃ Z : Set ℝ, Z.Countable ∧
      ∀ ρ ∈ Ioo l r, ρ ∉ Z → allowed ρ →
        RegularBridge allowed (Gate.Admitted (planeNet (completedGround hμ hR).net)
          (GNS.diagonal hμ hR)) B U V) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  apply h.regular_ae hα hw hb hu hv he
  intro allowed ha
  obtain ⟨Z,hZ,hg⟩ := hd allowed
  have hn : (volume : Measure ℝ) (Ioo l r) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hlr)).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo l r)) :=
    ⟨mt Measure.restrict_eq_zero.mp hn⟩
  have he' : ∀ᵐ ρ : ℝ, ρ ∉ Z := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hZ.measure_zero volume
  have ha' := ae_restrict_of_ae_restrict_of_subset
    (show Ioo l r ⊆ Ioi 0 from fun _ h => hl.trans h.1) ha
  obtain ⟨ρ,hρ,hz,haρ⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    ((ae_restrict_of_ae he').and ha')).exists
  exact hg ρ hρ hz haρ

end UniqueCFT.FixedArmLimit
end
