module

public import StressTensor.IsingIII.EvenPair.Coefficient
public import StressTensor.IsingIII.EvenPair.DiscLimit
public import StressTensor.IsingIII.EvenPair.Finite.Point
public import StressTensor.IsingIII.EvenPair.Lift.Main

/-! Decomposition for the physical projection. The nonzero centered readout
makes the scalar normalization invertible at every pair of distinct points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open RadialSpin.Odd (insertAt)
open UniqueCFT.Diamond.Domain (HeatField)
open StressTensor.IsingIII.EvenPair.Radial
open StressTensor.IsingIII.EvenPair.Tensor (Comparison)
open RadialSpin.Odd (magnet magnet_facts insert_bounded)
open Exterior (shellMap)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor} {Δ : ℝ}
    (H : IsMagneticCFTLimit ν z μ R Δ) (M : RealTime.Unit.Model μ R p)
    (ha : IsVanishingMesh a)
    {X Y : Plane.Place} {r u t C : ℝ}

local notation "η" => Probe.law μ p
local notation "lim₀" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full H p) ha
local notation "scale₀" => Probe.scale H p
local notation "conf₀" => Probe.conformal H p
local notation "m₀" => RadialSpin.Odd.magnet H p

variable (F : Plane.Profile) (P : GNS.space R →L[ℂ] GNS.space R)

theorem projected_wave (hself : IsSelfAdjoint P)
    (hv : P (GNS.vacuum R) = GNS.vacuum R)
    (he : ∀ x, Generation.Parity.flip H (P x) = P x)
    (hL : Generation.Wedge.Lifts R P)
    (hT : ∀ t : ℝ, 0 ≤ t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x)) (hxy : X ≠ Y) :
    ∃ (α : ℂ) (β γ : level scale₀ (2*Δ) × level scale₀ (2*Δ)) (δ : ℂ),
      ∀ t : ℝ, 0 < t → P (Point.point M lim₀ F t X Y) =
        α • doubleWave M lim₀ scale₀ m₀ X Y t + complexSingle M lim₀ scale₀ X β t +
          complexSingle M lim₀ scale₀ Y γ t + δ • GNS.vacuum R := by
  obtain ⟨K,hK,_⟩ := Probe.kernel H p
  obtain ⟨W,B,_,hW,hl⟩ := exists_lifted_wave H M lim₀ F P hself hv hL hT hK hxy
  exact even_coefficients H M ha hK hxy W (fun t => P (Point.point M lim₀ F t X Y))
    (fun _ _ => he _) hW hl

theorem projected_point (hself : IsSelfAdjoint P)
    (hv : P (GNS.vacuum R) = GNS.vacuum R)
    (he : ∀ x, Generation.Parity.flip H (P x) = P x)
    (hL : Generation.Wedge.Lifts R P)
    (hT : ∀ t : ℝ, 0 ≤ t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    (hn : Nonzero M lim₀ F P) (hxy : X ≠ Y) :
    ∃ (α : ℂ) (β γ : level scale₀ (2*Δ) × level scale₀ (2*Δ)) (δ : ℂ),
      ∀ t : ℝ, 0 < t → P (Point.point M lim₀ F t X Y) =
        α • Point.point M lim₀ F t X Y + complexSingle M lim₀ scale₀ X β t +
          complexSingle M lim₀ scale₀ Y γ t + δ • GNS.vacuum R := by
  obtain ⟨K,hK,_⟩ := Probe.kernel H p
  obtain ⟨b,hb⟩ := point_scalar H M ha F hK hxy
  have hne : b ≠ 0 := by
    intro h
    obtain ⟨t,ξ,ht,_,hξ⟩ := Finite.detect_point M lim₀ F P hself hn X Y hxy
    exact hξ (by rw [hb t ht, h, zero_smul, map_zero, inner_zero_right])
  obtain ⟨α,β,γ,δ,hα⟩ := projected_wave H M ha F P hself hv he hL hT hxy
  refine ⟨α / (b:ℂ), β, γ, δ, fun t ht => ?_⟩
  rw [hα t ht, hb t ht, ← Complex.coe_smul, ← mul_smul,
    div_mul_cancel₀ α (Complex.ofReal_ne_zero.mpr hne)]

#check @projected_wave
#print axioms projected_wave
#check @projected_point
#print axioms projected_point

end StressTensor.IsingIII.EvenPair
end
