module

public import StressTensor.IsingIII.WardCharge.Observable.Shell
public import StressTensor.IsingIII.WardCharge.Observable.Reading
import StressTensor.IsingIII.WardCharge.Observable.Window.Main
import StressTensor.IsingIII.WardCharge.Observable.Window.Transfer
import StressTensor.IsingIII.WardCharge.Observable.Annulus.Main
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-! A tensor window in the buffered annulus represents all exterior
magnetic products simultaneously in the original physical law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace
open UniqueCFT.Radial (Ambient)
open UniqueCFT.Coupling (localField_le)
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

private theorem integral_pairing {V : Point 2 → Ambient η} (hi : Integrable V volume)
    {Z G : TemperedField → ℝ} (hz : (∫ x, V x) =ᵐ[η.toMeasure] Z)
    (hg : MemLp G 2 η.toMeasure) :
    (∫ x, ∫ φ, V x φ * G φ ∂η.toMeasure) = ∫ φ, Z φ * G φ ∂η.toMeasure := by
  let Y := hg.toLp G
  have hy : Y =ᵐ[η.toMeasure] G := hg.coeFn_toLp
  have he (X : Ambient η) : ⟪Y,X⟫ = ∫ φ, X φ * G φ ∂η.toMeasure := by
    rw [real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hy] with φ hφ
    rw [Real.inner_apply, hφ]
  simp_rw [← he]
  rw [integral_inner hi, he]
  exact integral_congr_ae (hz.mono fun φ hφ => congrArg (· * G φ) hφ)

/-- The same freely chosen shell radius works throughout the window.
The magnetic slots may meet and their supports may touch either sphere. -/
theorem annular_representative (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {r : ℝ} (hr : 0 < r) {H : Point 2 → Tensor} (hH : IsTensorTest H)
    (hs : ∀ x ∈ tsupport H, 9 * r / 4 ≤ radius x ∧ radius x ≤ 11 * r / 4) :
    ∃ Z, Reading.Represents μ T r H Z := by
  obtain ⟨S⟩ := exists_calibrated_shell h hℓ hT
  have hρ : 0 < r / 100 := by positivity
  obtain ⟨Z,B,hB,hm,hb,hz⟩ := S.local_version hρ hH
    (fun x hx => ball_in_annulus hr (hs x hx))
  let c := (Joint.probeScale μ S.p)⁻¹
  refine ⟨fun φ => Z (c • φ), hm.comp (KernelScale.local_multiplier _ c),
    ⟨B,hB,fun _ => hb _⟩,?_⟩
  intro m f hf hu
  apply represents_in_law h S.p (hm.mono (localField_le _) le_rfl) hb f
  refine (represents_at S.tangent S.stressAt h.1.1 h.2.1.nonzero S.smeared hf hH hρ
    (fun x hx i u hy => annulus_separation hr (hs x hx) (hu i u hy))).trans ?_
  exact integral_pairing (S.integrable_stress hρ hH) hz (UniqueCFT.field_product_memLp S.tangent f)

end StressTensor.IsingIII.WardCharge.Observable
end
