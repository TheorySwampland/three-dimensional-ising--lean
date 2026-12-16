module

public import UniqueCFT.Model.Loop.RollAverage

/-! Relative to the unit disk the scale of a physical sample differs
by a fixed logarithmic translation. This is valid on every extracted
sequence, which suffices for scalar convergence on the original one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open Selection Selection.Loop Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {B U V : Set ℂ} {v r : ℝ} (h : FixedArmLimit hμ hR α t) (hα : 0 < α)

include h hα

theorem moving_scale
    (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t (GNS.unitContact hμ hR) r)
    (v : ℝ) (hr : 0 < r)
    (ht : ∀ τ : ℕ → ℝ, FixedArmLimit hμ hR α τ →
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν τ (GNS.unitContact hμ hR) r) →
      Curve.Transfers (planeEntropy ν) (exp ∘ τ) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) B U V) :
    Tendsto (fun n => Curve.reading (planeEntropy ν) (exp (t n+v)*r) B U V) atTop
      (𝓝 (Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) B U V).toReal) := by
  have hm := ht _ (h.translate hα (v+log r)) (translated_radii hg _)
  simpa only [Function.comp_apply,← add_assoc,exp_add,exp_log hr] using hm.2

theorem integral_of_radii {F : ℝ → ℝ} {b : ℝ}
    (ht : ∀ τ : ℕ → ℝ, FixedArmLimit hμ hR α τ →
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν τ (GNS.unitContact hμ hR) r) →
      Tendsto (fun n => F (τ n)) atTop (𝓝 b)) :
    Tendsto (fun n => F (t n)) atTop (𝓝 b) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨θ,_,hm⟩ := strictMono_subseq_of_tendsto_atTop hf
  obtain ⟨ψ,hψ,hg⟩ := (h.subsequence hm).extract hα
  exact ⟨θ ∘ ψ,ht _ (h.subsequence (hm.comp hψ)) hg⟩

end UniqueCFT.FixedArmLimit
end
