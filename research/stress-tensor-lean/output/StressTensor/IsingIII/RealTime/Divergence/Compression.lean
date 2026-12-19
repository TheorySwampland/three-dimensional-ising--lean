module

public import StressTensor.IsingIII.RealTime.Segment

/-! A uniformly bounded real-linear family of sample readings gives
a continuous real-linear family of complex operators on the original
magnetic Hilbert space, independently of the positions of the cuts. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Divergence

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open scoped Topology InnerProductSpace

variable {η : FieldLaw} {f g k : Ambient η}

theorem multiplier_add (hf : Joint.Capped (μ := η) f) (hg : Joint.Capped (μ := η) g)
    (hk : Joint.Capped (μ := η) k) (he : k = f + g) (u : Bulk η) :
    multiplier hk u = multiplier hf u + multiplier hg u := by
  subst k
  apply Lp.ext
  filter_upwards [multiplier_ae hk u, multiplier_ae hf u, multiplier_ae hg u,
    Lp.coeFn_add f g, Lp.coeFn_add (multiplier hf u) (multiplier hg u)]
      with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄, Pi.add_apply, Complex.ofReal_add, add_mul, h₅, Pi.add_apply, h₂, h₃]

theorem multiplier_smul (hf : Joint.Capped (μ := η) f) (hg : Joint.Capped (μ := η) g)
    (c : ℝ) (he : g = c • f) (u : Bulk η) :
    multiplier hg u = (c : ℂ) • multiplier hf u := by
  subst g
  apply Lp.ext
  filter_upwards [multiplier_ae hg u, multiplier_ae hf u, Lp.coeFn_smul c f,
    Lp.coeFn_smul (c : ℂ) (multiplier hf u)] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₃, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, h₄,
    Pi.smul_apply, smul_eq_mul, h₂]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E →ₗ[ℝ] Ambient (Probe.law μ p)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ u : E, ∀ᵐ ω ∂(Probe.law μ p).toMeasure, |F u ω| ≤ B * ‖u‖)

theorem capped (u : E) (hb : ∀ u : E,
    ∀ᵐ ω ∂(Probe.law μ p).toMeasure, |F u ω| ≤ B * ‖u‖) :
    Joint.Capped (μ := Probe.law μ p) (F u) := ⟨_, hb u⟩

/-- Multiplication on bulk samples followed by the receiving-plane adjoint. -/
def compression (l r : ℝ) : E →L[ℝ] (GNS.space R →L[ℂ] GNS.space R) :=
  LinearMap.mkContinuous {
    toFun := fun u => segment M hμ (capped F u hb) l r
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro ξ
      simp only [segment, ContinuousLinearMap.comp_apply, add_apply]
      rw [multiplier_add (capped F u hb) (capped F v hb) (capped F (u+v) hb) (map_add F u v),
        map_add]
    map_smul' := by
      intro c u
      apply ContinuousLinearMap.ext
      intro ξ
      simp only [RingHom.id_apply, segment, ContinuousLinearMap.comp_apply, smul_apply]
      rw [multiplier_smul (capped F u hb) (capped F (c • u) hb) c (map_smul F c u),
        map_smul, Complex.coe_smul]
  } B (fun u => segment_norm M hμ (capped F u hb) (mul_nonneg hB (norm_nonneg _)) (hb u) l r)

theorem compression_apply (l r : ℝ) (u : E) :
    compression M hμ F hB hb l r u = segment M hμ (capped F u hb) l r := rfl

end StressTensor.IsingIII.RealTime.Divergence
end
