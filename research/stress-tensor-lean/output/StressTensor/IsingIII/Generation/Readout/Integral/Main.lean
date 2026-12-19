module

public import StressTensor.IsingIII.Generation.Readout.Integral.Product
public import StressTensor.IsingIII.RealTime.Form
public import StressTensor.IsingIII.RealTime.Translate

/-! One unit of heat after two successive initial-plane multiplications.
Moving the stress to time −2 puts the right endpoint at the actual
initial plane. The Euclidean stress has only its single Wick phase. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Readout.Integral

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open StressTensor.IsingIII.RealTime
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero foot_join)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p) (Z : Place)

/-- Translation of the stress segment with gaps one and two. -/
theorem bare_segment (A : Tensor) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    D.bare M Z A one_pos two_pos =
      segment M (tangent h p ha) (D.capped (join (-2) Z) A hρ) (-3) 0 := by
  have he := D.translate (timeShiftVec 2 (join (-2) Z 0))
    (join 0 (Plane.foot (join (-2) Z))) ρ A
  rw [place_time, join_zero, foot_join] at he
  rw [D.bare_eq M Z A one_pos two_pos hρ (le_min hr (hr.trans one_le_two)),
    segment_translate M _ _ (D.capped (join (-2) Z) A hρ) he,
    show (-2 : ℝ) + -1 = -3 by norm_num, neg_add_cancel]

/-- The two unbounded fields enter only through their graph values.
The stress radius may be chosen freely in the available gap. -/
theorem formula (F : Plane.Profile) {u v : Plane.trials} {x y : GNS.space R}
    (hx : Plane.Product (F.limit (tangent h p ha) v)
      (M.identification (tangent h p ha) (GNS.vacuum R)) (M.identification (tangent h p ha) x))
    (hy : Plane.Product (F.limit (tangent h p ha) u)
      (M.identification (tangent h p ha) x) (M.identification (tangent h p ha) y))
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    ⟪D.gap M Z 0 0 one_pos one_pos (GNS.vacuum R), (timeHeat R).T 1 y⟫_ℂ =
      RealTime.phase 0 0 * ((∫ ω, D.data.stress (join (-2) Z) ρ (component 0 0) ω *
        F.limit (tangent h p ha) u ω * F.limit (tangent h p ha) v ω
          ∂(Probe.law μ p).toMeasure : ℝ) : ℂ) := by
  have he := D.gap_shorten M Z 0 0 one_pos two_pos one_pos one_pos le_rfl one_le_two
    (GNS.vacuum R) y
  rw [sub_self, (timeHeat R).zero, show (2 : ℝ) - 1 = 1 by norm_num] at he
  rw [← ContinuousLinearMap.adjoint_inner_right, D.gap_adjoint, ← he, D.gap_inner,
    bare_segment D M Z _ hρ hr]
  exact congrArg (RealTime.phase 0 0 * ·) (segment_pair M (tangent h p ha)
    (D.capped (join (-2) Z) (component 0 0) hρ) (-3) hx hy)

end StressTensor.IsingIII.Generation.Readout.Integral
end
