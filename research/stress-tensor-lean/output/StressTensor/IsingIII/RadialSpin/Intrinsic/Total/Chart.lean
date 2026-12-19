module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Total.Basic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Basic
public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic

/-! Transport totality from the physical point vectors to the real
sphere. Orthogonality of two real states becomes a complex equality,
and the strictly positive magnetic chart weights cancel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

/-- Only the action of the unitary on ordered exterior point
configurations is used. The empty configuration has weight one. -/
theorem total_of_chart (U : Sphere (Probe.law η p) ≃ₗᵢ[ℂ] UniqueCFT.GNS.space R)
    (hchart : ∀ {n : ℕ} {Y : Config 2 n}, Function.Injective Y → (∀ i, 1 < radius (Y i)) →
      OPE.Buffered.Magnetic.Ordered (fun i => DoubleCone.k (UniqueCFT.Kelvin.inv (Y i))) →
      U (embed (exterior h p ha Y)) = (∏ i, DoubleCone.euclideanScale (Y i) ^ Δ) •
        OPE.Buffered.Magnetic.vector h (fun i => DoubleCone.k (UniqueCFT.Kelvin.inv (Y i))))
    (hsep : ∀ z : UniqueCFT.GNS.space R, (∀ {n : ℕ} {Y : Config 2 n}, Y ∈ box n →
      OPE.Buffered.Magnetic.Ordered (fun i => DoubleCone.k (UniqueCFT.Kelvin.inv (Y i))) →
      ⟪OPE.Buffered.Magnetic.vector h (fun i => DoubleCone.k (UniqueCFT.Kelvin.inv (Y i))),
        z⟫_ℂ = 0) → z = 0) :
    Total h p ha := by
  intro x hx
  apply embed.injective
  apply U.injective
  rw [map_zero, map_zero]
  apply hsep
  intro n Y hY hk
  have hr := box_radius hY
  have hp : 0 < ∏ i, DoubleCone.euclideanScale (Y i) ^ Δ := by
    refine Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (DoubleCone.euclideanScale_pos ?_) Δ
    intro he
    exact (hr i).ne ((congrArg radius he).trans DoubleCone.radius_ex).symm
  have hz : ⟪exterior h p ha Y, x⟫_ℝ = 0 := hx ⟨n, Y, hY⟩
  have hw : ⟪U (embed (exterior h p ha Y)), U (embed x)⟫_ℂ = 0 := by
    rw [U.inner_map_map, embed_inner, hz, Complex.ofReal_zero]
  rw [hchart (box_injective hY) hr hk, ← Complex.coe_smul, inner_smul_left] at hw
  exact (mul_eq_zero.mp hw).resolve_left (by simpa using Complex.ofReal_ne_zero.mpr hp.ne')

end StressTensor.IsingIII.RadialSpin.Intrinsic
end

set_option pp.proofs true in
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.total_of_chart
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.total_of_chart
