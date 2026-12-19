module

public import StressTensor.IsingIII.EvenPair.Projection
public import StressTensor.IsingIII.EvenPair.Cross
public import StressTensor.IsingIII.EvenPair.Diagonal.Main
public import StressTensor.IsingIII.EvenPair.Window.Recovery

/-! Fixing the separated two-point sector. The finite-dimensional argument
retains the entire possible one-end level at twice the magnetic dimension.
Its diagonal matrix elements rule out contributions except at finitely many
partners for each endpoint. Continuity removes the exceptions. -/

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

theorem fixed_subspace (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : Submodule ℝ A) [FiniteDimensional ℝ L]
    (S : Plane.Place → (L × L) →ₗ[ℝ] (ℝ → GNS.space R)) (w : ℝ → ℝ)
    (hself : IsSelfAdjoint P) (hid : ∀ v, P (P v) = P v)
    (hfix : P (GNS.vacuum R) = GNS.vacuum R) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hn : Nonzero M hμ F P)
    (hcenter : ∀ x b t, 0 < t → ⟪GNS.vacuum R,S x b t⟫_ℂ = 0)
    (hd : ∀ x b, Finite.Decays w (S x b) (S x b) → ∀ t, 0 < t → S x b t = 0)
    (hSS : ∀ x y, x ≠ y → ∀ b c, Finite.Decays w (S x b) (S y c))
    (hYS : ∀ x y, x ≠ y → ∀ z b,
      Finite.Decays w (fun t => Point.point M hμ F t x y) (S z b))
    (hYY : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → Finite.Decays w
      (fun t => Point.point M hμ F t x y) (fun t => Point.point M hμ F t x z))
    (hdec : ∀ x y, x ≠ y → ∃ (a : ℂ) (b c : L × L) (d : ℂ), ∀ t, 0 < t →
      P (Point.point M hμ F t x y) =
        a • Point.point M hμ F t x y + S x b t + S y c t + d • GNS.vacuum R)
    (x y : Plane.Place) (hxy : x ≠ y) (t : ℝ) (ht : 0 < t) :
    P (Point.point M hμ F t x y) = Point.point M hμ F t x y :=
  Finite.fixed_point M hμ F P S w hself hid hfix hw hn hcenter hd hSS hYS hYY hdec x y hxy t ht

set_option maxHeartbeats 300000 in
theorem fixes_point (hself : IsSelfAdjoint P) (hid : ∀ x, P (P x) = P x)
    (hv : P (GNS.vacuum R) = GNS.vacuum R)
    (he : ∀ x, Generation.Parity.flip H (P x) = P x)
    (hL : Generation.Wedge.Lifts R P)
    (hT : ∀ t : ℝ, 0 ≤ t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    (hn : Nonzero M lim₀ F P)
    (X Y : Plane.Place) (hxy : X ≠ Y) (t : ℝ) (ht : 0 < t) :
    P (Point.point M lim₀ F t X Y) = Point.point M lim₀ F t X Y := by
  let := finite_level lim₀ scale₀ (2*Δ)
  have hΔ := Probe.dimension_pos H
  exact fixed_subspace M F P lim₀ (level scale₀ (2*Δ)) (complexSingle M lim₀ scale₀)
    (fun s : ℝ => s^(2*Δ)) hself hid hv (weight_tendsto_zero hΔ) hn
    (fun x b s _ => complexSingle_centered M lim₀ scale₀ hΔ x b s)
    (complexSingle_zero_of_decays M lim₀ scale₀)
    (fun _ _ h => single_single_decay M lim₀ scale₀ hΔ h)
    (fun _ _ h => point_single_decay H M ha F h)
    (fun _ _ _ h k l => point_point_decay H M ha F h k l)
    (fun _ _ h => projected_point H M ha F P hself hv he hL hT hn h)
    X Y hxy t ht

theorem fixes_separated (hself : IsSelfAdjoint P) (hid : ∀ x, P (P x) = P x)
    (hv : P (GNS.vacuum R) = GNS.vacuum R)
    (he : ∀ x, Generation.Parity.flip H (P x) = P x)
    (hL : Generation.Wedge.Lifts R P)
    (hT : ∀ t : ℝ, 0 ≤ t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    (hn : Nonzero M lim₀ F P) :
    FixesSeparated M lim₀ F P :=
  Window.fixesSeparated M lim₀ F P (fixes_point H M ha F P hself hid hv he hL hT hn)

#check @fixed_subspace
#print axioms fixed_subspace
#check @fixes_point
#print axioms fixes_point
#check @fixes_separated
#print axioms fixes_separated

end StressTensor.IsingIII.EvenPair
end
