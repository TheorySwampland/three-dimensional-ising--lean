module

public import StressTensor.ThreePoint.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.Charge.Insertion
import StressTensor.Charge.Window
import StressTensor.ThreePoint.Main
import StressTensor.Trace

/-! The Ward-normalized stress-magnetization-magnetization coefficient.
Both magnetic windows shrink quadratically in the radius of a dilation.
The actual lattice limit removes the scalar strain before the separated
formula is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {R : WightmanFamily 2} {T : StressInsertion} {Δ c : ℝ}

/-- The only magnetic input needed for the charge measurement is the
normalized two-point law on separated probes. -/
theorem coefficient_of_pair {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K)
    (hu : ∀ x y : Point 2, x ≠ y → K 2 ![x, y] = radius (x - y) ^ (-2 * Δ))
    (hl : HasSmearedLimit ν z ℓ T) (hw : HasWardIdentity μ Δ T)
    (ha : AgreesAtSeparation T) (h3 : ThreePoint.HasThreePoint Δ T.kernel c) :
    c = -(3 * Δ) / (8 * Real.pi) := by
  obtain ⟨χ, f, F, w⟩ := exists_window Δ
  obtain ⟨hi, hlim⟩ := w.insertion_limit c
  have he : (fun t => ∫ p, insertion Δ c χ f t p) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t => ∫ q, response Δ f F t q) := by
    filter_upwards [self_mem_nhdsWithin, w.tests, w.separated, hi] with t ht htest hd hit
    change 0 < t at ht
    obtain ⟨a, b, v, H, ρ, hv, hs, hH, hρ, hu', hx, hy, hF, hb⟩ := htest
    have hab := compact_pair (dilated_support (sq_pos_of_pos ht) hx w.compact).1
      (outer_support (sq_pos_of_pos ht) hy w.compact).1
    rw [w.insertion_eq ht hd hit ha h3 hx hy hH hu', ward_pair hl hw hab hv hs hH hρ hb,
      w.response_eq ht hd hK hu hF hy]
  have h := tendsto_nhds_unique (hlim.congr' he) w.response_limit
  apply (eq_div_iff (by positivity : 8 * Real.pi ≠ 0)).mpr
  linarith

/-- Equation (15) with the exact magnetic witness of the challenge. -/
theorem coefficient (h : IsMagneticCFTLimit ν z μ R Δ) (hl : HasSmearedLimit ν z ℓ T)
    (hw : HasWardIdentity μ Δ T) (ha : AgreesAtSeparation T)
    (h3 : ThreePoint.HasThreePoint Δ T.kernel c) : c = -(3 * Δ) / (8 * Real.pi) := by
  obtain ⟨K, hK, _, hu⟩ := h.2.2.1.2
  exact coefficient_of_pair hK hu hl hw ha h3

theorem normalized (h : IsMagneticCFTLimit ν z μ R Δ) (hl : HasSmearedLimit ν z ℓ T)
    (hw : HasWardIdentity μ Δ T) (ha : AgreesAtSeparation T)
    (h3 : ThreePoint.HasThreePoint Δ T.kernel c) : HasMagneticThreePoint Δ T.kernel := by
  rw [ThreePoint.normalized_iff, ← coefficient h hl hw ha h3]
  exact h3

/-- Full three-point formula from the two lattice limits, the Ward
identity, consistency on separated tests and primary covariance. -/
theorem of_primary (h : IsMagneticCFTLimit ν z μ R Δ) (hl : HasSmearedLimit ν z ℓ T)
    (hw : HasWardIdentity μ Δ T) (ha : AgreesAtSeparation T)
    (hs : HasSeparatedLimit ν z ℓ T.kernel) (hp : IsPrimary Δ T.kernel) :
    HasMagneticThreePoint Δ T.kernel :=
  normalized h hl hw ha (ThreePoint.three_point hp (symmetric_traceless hs))

end StressTensor.Charge
end
