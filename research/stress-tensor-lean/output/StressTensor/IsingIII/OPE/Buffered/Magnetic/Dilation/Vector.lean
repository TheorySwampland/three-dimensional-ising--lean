module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Dilation
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit
import StressTensor.Shear.Fusion.Probe

/-! Dilation of ordered point vectors obtained as limits of narrowing
windows, in both directions of the physical unitary equivalence. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Filter

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ r : ℝ} {n : ℕ} {X : Config 2 n}

theorem Ordered.smul (hX : Ordered X) (hr : 0 < r) :
    Ordered (fun i => r • X i) :=
  ⟨fun i => mul_pos hr (hX.1 i), fun {_ _} hij => mul_lt_mul_of_pos_left (hX.2 hij) hr⟩

/-- Narrowing windows stay normalized after dilation. -/
theorem Narrows.pushWord {u : ℕ → OrderedTest n} (hu : Narrows X u) (hr : 0 < r) :
    Narrows (fun i => r • X i) (fun k => pushWord hr (u k)) := by
  intro i
  have he (k : ℕ) : Shear.Fusion.transport 0 hr ((u k).f i) =
      (StressTensor.IsingIII.OPE.Buffered.Magnetic.pushWord hr (u k)).f i := by
    ext y
    rw [Shear.Fusion.transport_apply, sub_zero, pushWord_apply]
  have ht := Shear.Fusion.pinch_transport (hu i) 0 hr
  simp only [zero_add, he] at ht
  exact ht

/-- The magnetic point vector has one power of the magnetic weight
for each insertion. -/
theorem dilation_vector (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r) (hX : Ordered X) :
    Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r (vector h X) =
      ((r^Δ)^n) • vector h (fun i => r • X i) := by
  obtain ⟨u,hu⟩ := hX.exists_narrowing
  have ht := tendsto_vector h (hX.smul hr) (hu.pushWord hr)
  refine tendsto_nhds_unique_of_eventuallyEq
    (((Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r).continuous.tendsto _).comp
      (tendsto_vector h hX hu)) (ht.const_smul ((r^Δ)^n)) ?_
  exact Eventually.of_forall fun k => dilation_word h hr (u k)

/-- The inverse unitary acts with reciprocal weight at the contracted
configuration. -/
theorem dilation_symm_vector (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r) (hX : Ordered X) :
    (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r).symm (vector h X) =
      ((r^Δ)^n)⁻¹ • vector h (fun i => r⁻¹ • X i) := by
  have he : (fun i => r • r⁻¹ • X i) = X := funext fun i => smul_inv_smul₀ hr.ne' _
  apply (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← Complex.coe_smul, map_smul, Complex.coe_smul,
    dilation_vector h hr (hX.smul (inv_pos.mpr hr)), he,
    inv_smul_smul₀ (pow_ne_zero n (Real.rpow_pos_of_pos hr Δ).ne')]

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
