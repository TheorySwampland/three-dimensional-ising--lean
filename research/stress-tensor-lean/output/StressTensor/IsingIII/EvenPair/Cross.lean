module

public import StressTensor.IsingIII.EvenPair.DiscLimit

/-! Transfer the vanishing short-time matrix elements to the original
point families, including two pairs sharing a spatial endpoint. -/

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

open StressTensor.IsingIII.EvenPair.Finite (Decays)

variable (F : Plane.Profile) {Z : Plane.Place}

theorem point_single_decay (hxy : X ≠ Y) (Z : Plane.Place)
    (b : level scale₀ (2*Δ) × level scale₀ (2*Δ)) :
    Decays (fun t : ℝ => t^(2*Δ)) (fun t => Point.point M lim₀ F t X Y)
      (complexSingle M lim₀ scale₀ Z b) := by
  obtain ⟨K,hK,_⟩ := Probe.kernel H p
  obtain ⟨c,hc⟩ := point_scalar H M ha F hK hxy
  have hm := (magnet_facts H p ha).2.2.1
  have h := double_single_decay M lim₀ scale₀ (Probe.dimension_pos H) hm hxy Z b
  refine Tendsto.congr' ?_ (h.symm.real_smul_right c).symm
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hc t ht, Pi.smul_apply]

theorem point_point_decay (hxy : X ≠ Y) (hxz : X ≠ Z) (hyz : Y ≠ Z) :
    Decays (fun t : ℝ => t^(2*Δ)) (fun t => Point.point M lim₀ F t X Y)
      (fun t => Point.point M lim₀ F t X Z) := by
  obtain ⟨K,hK,_⟩ := Probe.kernel H p
  obtain ⟨b,hb⟩ := point_scalar H M ha F hK hxy
  obtain ⟨c,hc⟩ := point_scalar H M ha F hK hxz
  have hm := (magnet_facts H p ha).2.2.1
  have h := double_double_decay M lim₀ scale₀ (Probe.dimension_pos H) hm hxy hxz hyz
  refine Tendsto.congr' ?_ ((h.symm.real_smul_right b).symm.real_smul_right c)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hb t ht, hc t ht, Pi.smul_apply, Pi.smul_apply]

theorem weight_tendsto_zero (hΔ : 0 < Δ) :
    Tendsto (fun t : ℝ => t^(2*Δ)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd : 0 < 2*Δ := mul_pos zero_lt_two hΔ
  simpa only [id_eq, Real.zero_rpow hd.ne'] using ht.rpow_const (Or.inr hd.le)

#check @point_single_decay
#print axioms point_single_decay
#check @point_point_decay
#print axioms point_point_decay
#check @weight_tendsto_zero
#print axioms weight_tendsto_zero

end StressTensor.IsingIII.EvenPair
end
