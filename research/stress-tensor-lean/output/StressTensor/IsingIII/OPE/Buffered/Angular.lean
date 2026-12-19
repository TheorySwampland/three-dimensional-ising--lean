module

public import StressTensor.IsingIII.OPE.Buffered.Norm
public import StressTensor.IsingIII.OPE.Buffered.Average
import StressTensor.IsingIII.RealTime.Divergence.Compression
import Mathlib.Tactic.Linarith

/-! Angular extraction in the operator norm. The integral is the
Bochner integral of the damped operators on the original magnetic
space. Its input law can depend on every other parameter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale (space)
open Joint
open UniqueCFT UniqueCFT.GNS.Spectrum RealTime
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

variable (M : RealTime.Unit.Model μ R p) {r s t : ℝ}

/-- The compression at fixed gaps is real linear in the tensor. -/
def bareLinear (y : Place) (hs : 0 < s) (ht : 0 < t) :
    Tensor →ₗ[ℝ] (GNS.space R →L[ℂ] GNS.space R) where
  toFun A := D.bare M y A hs ht
  map_add' := by
    intro A B
    apply ContinuousLinearMap.ext
    intro ξ
    simp only [Source.bare, RealTime.segment, ContinuousLinearMap.comp_apply, add_apply]
    rw [Divergence.multiplier_add (D.capped _ A (lt_min hs ht)) (D.capped _ B (lt_min hs ht)) (D.capped _ (A+B) (lt_min hs ht))
      (D.stress_add _ _ A B), map_add]
  map_smul' := by
    intro c A
    apply ContinuousLinearMap.ext
    intro ξ
    simp only [RingHom.id_apply, Source.bare, RealTime.segment, ContinuousLinearMap.comp_apply,
      smul_apply]
    rw [Divergence.multiplier_smul (D.capped _ A (lt_min hs ht)) (D.capped _ (c • A) (lt_min hs ht)) c
      (D.stress_smul _ _ c A), map_smul, Complex.coe_smul]

theorem bare_traceless (y : Place) (hs : 0 < s) (ht : 0 < t) :
    bareLinear D M y hs ht 1 = 0 := by
  obtain ⟨B,_,hb⟩ := D.bare_bound M
  change D.bare M y 1 hs ht = 0
  apply norm_le_zero_iff.mp
  simpa only [D.tensor.traceless, norm_zero, mul_zero] using hb 1 y hs ht

/-- A single right neighborhood works for every tensor center, both
gaps, every unit direction and every spherical law with second moment
I/3. Integrability here is in operator norm. -/
theorem uniform_angular_damped (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (M : RealTime.Unit.Model μ R p) (y : Place) (e : Point 2),
      radius e = 1 → ∀ (s t : ℝ) (hs : d ≤ s) (ht : d ≤ t),
      ∀ ω : Measure (Point 2), IsProbabilityMeasure ω → (∀ᵐ f ∂ω, radius f = 1) →
        (∀ i j : Fin 3, (∫ f, f i * f j ∂ω) = if i = j then (1 : ℝ) / 3 else 0) →
        Integrable (fun f => dampedPair D M y f s t r) ω ∧
        ‖(r ^ 3)⁻¹ • (dampedPair D M y e s t r - ∫ f, dampedPair D M y f s t r ∂ω) -
          (-(3 * Δ) / (8 * Real.pi * C)) • D.bare M y (Matrix.vecMulVec e e)
            (hd.trans_le hs) (hd.trans_le ht)‖ < ε := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd)),
    uniform_damped D hℓ hT hd (half_pos hε)] with r hr hsmall hb M' y e he s t hs ht ω hω hu hm
  have hr' : 2*r < d := by linarith only [show r < d/2 from hsmall]
  have hcont := dampedPair_continuous D M' y hr (hr'.trans_le hs) (hr'.trans_le ht)
  obtain ⟨hi,hb'⟩ := angular_of_pair (e := e) (b := (r ^ 3)⁻¹)
    (c := -(3 * Δ) / (8 * Real.pi * C)) (ε := ε / 2) hcont
    (bare_traceless D M' y (hd.trans_le hs) (hd.trans_le ht))
    (fun f hf => (hb M' y e f he hf s t hs ht).le) ω hω hu hm
  exact ⟨hi, hb'.trans_lt (half_lt_self hε)⟩

end StressTensor.IsingIII.OPE.Buffered
end
