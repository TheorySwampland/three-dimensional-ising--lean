module

public import StressTensor.IsingIII.WardCharge.Observable.Calibration
public import StressTensor.IsingIII.WardCharge.Observable.Bound
public import StressTensor.Lower.Linear
import StressTensor.Lower.Window.Point
import UniqueCFT.Conformal.Radial.Affine
import Mathlib.Data.Matrix.Basis

/-! Continuity of the stress reading with a moving polarization, and
its integral over a window with room for a fixed shell. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open UniqueCFT.Radial (Ambient localSpace_mono shiftLp_continuous)
open UniqueCFT.Coupling (localField shiftLp)

namespace CalibratedShell

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {T : StressInsertion}
    (S : CalibratedShell ν z μ T) {ρ : ℝ} {H : Point 2 → Tensor} {U : Set (Point 2)}

theorem linear : Lower.Linear S.D.stress := by
  obtain ⟨_,_,⟨w⟩⟩ := UniqueCFT.Transfer.exists_realization S.tangent
  exact Lower.Window.linear_of_stress w S.stressAt

theorem zero_off (hρ : 0 < ρ) (x : Point 2) (hx : x ∉ tsupport H) :
    S.D.stress x ρ (H x) = 0 := by
  obtain ⟨A,he⟩ := S.linear x ρ hρ
  rw [he, image_eq_zero_of_notMem_tsupport hx, map_zero]

/-- Expand in a fixed basis before translating. Each basis vector has a
continuous translation orbit in the common magnetic Hilbert space. -/
theorem continuous_stress (hρ : 0 < ρ) (hH : IsTensorTest H) :
    Continuous (fun x => S.D.stress x ρ (H x)) := by
  obtain ⟨A,he⟩ := S.linear 0 ρ hρ
  have h (x : Point 2) : S.D.stress x ρ (H x) =
      ∑ i, ∑ j, H x i j • shiftLp S.tangent x (A (Matrix.single i j 1)) := by
    rw [S.translate,he]
    conv => lhs; rw [Matrix.matrix_eq_sum_single (H x)]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hH.2.2 i j).continuous.smul (shiftLp_continuous _ _)

theorem integrable_stress (hρ : 0 < ρ) (hH : IsTensorTest H) :
    Integrable (fun x => S.D.stress x ρ (H x)) volume := by
  apply (S.continuous_stress hρ hH).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hH.1.isCompact
  exact fun x hx => by_contra fun he => hx (S.zero_off hρ x he)

/-- A single measurable function represents the integral of all the
shell readings. Its uniform bound is independent of any magnetic test. -/
theorem local_version (hρ : 0 < ρ) (hH : IsTensorTest H)
    (hu : ∀ x ∈ tsupport H, Metric.ball x (2 * ρ) ⊆ U) :
    ∃ (Z : TemperedField → ℝ) (B : ℝ), 0 ≤ B ∧ Measurable[localField U] Z ∧
      (∀ φ, |Z φ| ≤ B) ∧
      (∫ x, S.D.stress x ρ (H x)) =ᵐ[(Probe.law μ S.p).toMeasure] Z := by
  have hi := S.integrable_stress hρ hH
  have hloc : (∫ x, S.D.stress x ρ (H x)) ∈ KernelScale.space (Probe.law μ S.p) U := by
    apply integral_local hi
    intro x
    by_cases hx : x ∈ tsupport H
    · exact localSpace_mono _ (hu x hx) (((S.coherent x).1 (H x)).inside ρ (2 * ρ) hρ
        (lt_two_mul_self hρ))
    rw [S.zero_off hρ x hx]
    exact Submodule.zero_mem _
  have hc : Continuous H := continuous_matrix fun i j => (hH.2.2 i j).continuous
  obtain ⟨B,hB,hb,_⟩ := S.bound ρ hρ _ (hH.1.isCompact.image hc)
  have he := integral_cap hH.1.isCompact hi (S.zero_off hρ)
    (fun x hx => hb x (H x) (Set.mem_image_of_mem _ hx))
  obtain ⟨Z,hZ,hb',hz⟩ := bounded_version hloc (mul_nonneg measureReal_nonneg hB) he
  exact ⟨Z,_,mul_nonneg measureReal_nonneg hB,hZ,hb',hz⟩

end CalibratedShell
end StressTensor.IsingIII.WardCharge.Observable
end
