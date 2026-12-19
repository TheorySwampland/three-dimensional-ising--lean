module

public import StressTensor.IsingIII.RadialSpin.Identification
public import UniqueCFT.Conformal.Radial.Essential
import StressTensor.KernelScale.Rectangles

/-! The same tensor line and the same magnetic representatives for every
positive realization. The cubic power comes from radial energy three,
and the exterior conditional expectation preserves the bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial UniqueCFT.Coupling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

/-- A sphere vector fixed before choosing a lattice calibration or a kernel. -/
structure Source (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) where
  W : Tensor →ₗ[ℝ] Space (Probe.law μ p)
  nonzero : W ≠ 0
  tensor : RadialSpin.Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.scale h p) W
  coherent : Joint.Coherent (RadialSpin.data h p ha W)
  represents : ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, 0 < ℓ.1 ∧ 0 < ℓ.2 →
    IsStressEnergyTensor ν z μ Δ ℓ T C → Joint.Represents (RadialSpin.data h p ha W) T.kernel

def source (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) : Source h p ha := by
  let H := RadialSpin.exists_common_multiplet h p ha
  exact ⟨H.choose, H.choose_spec.1, H.choose_spec.2.1, H.choose_spec.2.2.1,
    H.choose_spec.2.2.2⟩

namespace Source

variable (D : Source h p ha)

abbrev data := RadialSpin.data h p ha D.W

theorem separated {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (r : Fin k ⊕ Fin m → ℝ) (hr : Joint.DisjointRadii (Sum.elim x y) r) :
    T.kernel k m x y A =
      ∫ φ, ∏ i, D.data.slot x y A (r i) i φ ∂(Probe.law μ p).toMeasure :=
  (D.represents hℓ hT).variable D.coherent x y A r hr

theorem localized (q : Point 2) (A : Tensor) {r : ℝ} (hr : 0 < r) :
    D.data.stress q r A ∈ localSpace (Probe.law μ p) (Metric.ball q r) :=
  KernelScale.mem_ball_center ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.scale h p) q hr (fun s hs => ((D.coherent q).1 A).inside r s hr hs)

theorem translate (v q : Point 2) (r : ℝ) (A : Tensor) :
    shiftLp ((Probe.full h p).isSubsequentialScalingLimit ha) v (D.data.stress q r A) =
      D.data.stress (v + q) r A :=
  shiftLp_add _ _ _ _

theorem continuous (r : ℝ) (A : Tensor) : Continuous fun q => D.data.stress q r A :=
  shiftLp_continuous _ _

theorem stress_smul (q : Point 2) (r c : ℝ) (A : Tensor) :
    D.data.stress q r (c • A) = c • D.data.stress q r A := by
  simp only [data, RadialSpin.data, Shear.profile, map_smul, Submodule.coe_smul_of_tower]
  rw [smul_comm]

theorem stress_add (q : Point 2) (r : ℝ) (A B : Tensor) :
    D.data.stress q r (A + B) = D.data.stress q r A + D.data.stress q r B := by
  simp only [data, RadialSpin.data, Shear.profile, map_add, Submodule.coe_add, smul_add]

/-- Uniform on the entire sphere level, in the center and in the radius.
The bound retains the norm of the polarized state. -/
theorem shell_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Tensor) (q : Point 2) (r : ℝ), 0 < r →
      ∀ᵐ ω ∂(Probe.law μ p).toMeasure,
        |D.data.stress q r A ω| ≤ (r^3)⁻¹ * (B * ‖D.W A‖) := by
  let η := Probe.law μ p
  have hη := (Probe.full h p).isSubsequentialScalingLimit ha
  have hs := Probe.scale h p
  obtain ⟨B, hB, hb⟩ := mode_bound hη hs 3
  refine ⟨B, hB, ?_⟩
  intro A q r hr
  have hw := hb _ (D.tensor.mode A)
  unfold Essential at hw
  let F := move hs (-Real.log r) (D.W A).val
  have hf : ∀ᵐ ω ∂η.toMeasure, |F ω| ≤ B * ‖D.W A‖ := by
    filter_upwards [move_ae hs (-Real.log r) (D.W A).val,
      (sample_preserving hs (-Real.log r)).quasiMeasurePreserving.ae hw] with ω he hω
    exact (congrArg abs he).trans_le hω
  have hp : ∀ᵐ ω ∂η.toMeasure,
      |Shear.profile hs (D.W A) r ω| ≤ (r^3)⁻¹ * (B * ‖D.W A‖) := by
    filter_upwards [hf, Lp.coeFn_smul (r^3)⁻¹ F] with ω hω he
    change |((r^3)⁻¹ • F) ω| ≤ _
    rw [he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < (r^3)⁻¹)]
    exact mul_le_mul_of_nonneg_left hω (by positivity)
  have hc := KernelScale.projection_bound (μ := η) (U := {x : Point 2 | r < ‖x‖}) hp
  filter_upwards [shift_ae hη q (Shear.cube r (Shear.profile hs (D.W A) r)),
    (shift_preserving hη q).quasiMeasurePreserving.ae hc] with ω he hω
  exact (congrArg abs he).trans_le hω

end Source
end StressTensor.IsingIII.RealTime
end
