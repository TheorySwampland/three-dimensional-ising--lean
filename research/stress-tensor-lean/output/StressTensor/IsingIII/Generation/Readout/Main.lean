module

public import StressTensor.IsingIII.EvenPair.Basic
public import StressTensor.IsingIII.Generation.Readout.Fixed.Main
public import StressTensor.IsingIII.Generation.Readout.Integral.Main
public import StressTensor.IsingIII.Generation.Readout.Geometry
public import StressTensor.IsingIII.Generation.Readout.Pinched
public import StressTensor.IsingIII.Generation.Readout.Window
import StressTensor.Sampling
import Mathlib.Tactic.Linarith

/-! A single centered time-time stress point detects the two initial-plane
magnetic legs after a unit of heat. The exact limit holds at every
spatial location of the stress, before choosing the midpoint. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Readout

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join)
open scoped Topology InnerProductSpace
open RealTime (component phase_norm tangent)
open scoped SchwartzMap

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {X Y : Place}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)

/-- The equal-time magnetic pair sees the same exterior three-point
kernel, with one inverse variance unit for each magnetic leg. -/
theorem plane_limit (F : Plane.Profile) (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (A : Tensor) {q : Point 2} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hd : Joint.Apart (Sum.elim ![q] ![join 0 X, join 0 Y]) (2 * ρ)) :
    Tendsto (fun n => ∫ ω, D.data.stress q ρ A ω *
      F.limit (tangent h p ha) (Plane.moveTrial X (Plane.pointTrial n)) ω *
      F.limit (tangent h p ha) (Plane.moveTrial Y (Plane.pointTrial n)) ω
        ∂(Probe.law μ p).toMeasure) atTop
      (𝓝 (T.kernel 1 2 ![q] ![join 0 X, join 0 Y] ![A] / Joint.probeScale μ p ^ 2)) := by
  obtain ⟨K,hK,_,_⟩ := Probe.kernel h p
  have hl := fun n => (layer_limit (tangent h p ha) hK F
    (Plane.moveTrial X (Plane.pointTrial n)) (Plane.moveTrial Y (Plane.pointTrial n))
    (D.capped q A hρ)).const_mul (Joint.probeScale μ p ^ 2)
  have hdg := diagonal hl fun k hk =>
    pinched D hℓ hT A hρ hd (pinches F X hk) (pinches F Y hk)
  exact (hdg.div_const (Joint.probeScale μ p ^ 2)).congr fun _ =>
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (Probe.probeScale_pos h p).ne')

/-- No order of the two magnetic centers is needed on the initial plane. -/
theorem pair_limit (Z : Place) (F : Plane.Profile) (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hXY : X ≠ Y)
    {x y : ℕ → GNS.space R}
    (hx : ∀ n, Plane.Product
      (F.limit (tangent h p ha) (Plane.moveTrial Y (Plane.pointTrial n)))
      (M.identification (tangent h p ha) (GNS.vacuum R))
      (M.identification (tangent h p ha) (x n)))
    (hy : ∀ n, Plane.Product
      (F.limit (tangent h p ha) (Plane.moveTrial X (Plane.pointTrial n)))
      (M.identification (tangent h p ha) (x n)) (M.identification (tangent h p ha) (y n))) :
    Tendsto (fun n => ⟪D.gap M Z 0 0 one_pos one_pos (GNS.vacuum R),
      (timeHeat R).T 1 (y n)⟫_ℂ) atTop
      (𝓝 (RealTime.phase 0 0 * ((T.kernel 1 2 ![join (-2) Z] ![join 0 X, join 0 Y]
        ![component 0 0] / Joint.probeScale μ p ^ 2 : ℝ) : ℂ))) := by
  have ht : (-2 : ℝ) ≠ 0 := by norm_num
  have hs := separated_triple (raised_ne ht Z X) (raised_ne ht Z Y) (plane_ne hXY)
  obtain ⟨r,hr,hd⟩ := Joint.apart_mixed hs
  let ρ := min (r / 2) 1
  have hρ : 0 < ρ := lt_min (half_pos hr) one_pos
  have hle : 2 * ρ ≤ r := by linarith only [show ρ ≤ r / 2 from min_le_left _ _]
  have hu : Joint.Apart (Sum.elim ![join (-2) Z] ![join 0 X, join 0 Y]) (2 * ρ) :=
    fun i j hij => (mul_le_mul_of_nonneg_left hle zero_le_two).trans_lt (hd i j hij)
  have hw := plane_limit D F hℓ hT (component 0 0) hρ hu
  exact (((Complex.continuous_ofReal.tendsto _).comp hw).const_mul (RealTime.phase 0 0)).congr fun n =>
    (Integral.formula D M Z F (hx n) (hy n) hρ (min_le_right _ _)).symm

/-- Fixing the heated time-time stress smearings is sufficient. Neither
self-adjointness nor idempotence is required of the bounded map. -/
theorem nonzero (F : Plane.Profile) (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) {P : GNS.space R →L[ℂ] GNS.space R}
    (hP : ∀ f : 𝓢(Point 2, ℂ), P ((timeHeat R).T 1 (D.stress M 0 0 f (GNS.vacuum R))) =
      (timeHeat R).T 1 (D.stress M 0 0 f (GNS.vacuum R))) :
    EvenPair.Nonzero M (tangent h p ha) F P := by
  intro X Y hXY x y hx hy
  obtain ⟨hfix,horth⟩ := Fixed.point D M (center X Y) hP
  refine ⟨_,1,one_pos,hfix,horth,?_⟩
  intro hzero
  have he := tendsto_nhds_unique (pair_limit D M (center X Y) F hℓ hT hXY hx hy) hzero
  have hp := signal_pos hT.magneticThreePoint (Probe.dimension_pos h)
    (by norm_num : (-2 : ℝ) ≠ 0) hXY
  have hphase := norm_ne_zero_iff.mp ((phase_norm 0 0).trans_ne one_ne_zero)
  exact mul_ne_zero hphase (Complex.ofReal_ne_zero.mpr
    (div_pos hp (pow_pos (Probe.probeScale_pos h p) 2)).ne') he

end StressTensor.IsingIII.Generation.Readout
end
