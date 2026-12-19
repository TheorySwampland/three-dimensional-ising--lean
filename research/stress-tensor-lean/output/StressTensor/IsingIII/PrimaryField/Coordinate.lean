module

public import StressTensor.IsingIII.PrimaryField.Weight
public import StressTensor.IsingIII.PrimaryField.Transmission
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Total.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic

/-! A real coordinate of the complex sphere state is determined by
its exterior readings. The transmission test gives the radial energy
and kills every descendant from the preceding level. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter Set QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D hiding box Site
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (Index Kernel IsPrimaryKernel Reads NoHigherSpin)
open RadialSpin.Intrinsic
open scoped Topology

variable {n ℓ : ℕ} {Δ r : ℝ} {Y : Config 2 n} {c : Point 2} {K : Kernel ℓ}

open scoped RealInnerProductSpace
open RadialSpin.Odd

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scLaw" => Probe.scale h p
local notation "law" => Probe.law η p

/-- The real or imaginary part of one physical kernel, read on the
actual magnetic sphere. -/
def Pairs (K : Kernel ℓ) (P : ℂ →L[ℝ] ℝ) (W : Index ℓ → Space law) : Prop :=
  ∀ n, ∀ Y ∈ box n, ∀ v, ⟪exterior h p ha Y, W v⟫ = P (K n v Y)

variable {P : ℂ →L[ℝ] ℝ} {W : Index ℓ → Space (Probe.law η p)} (hK : IsPrimaryKernel Δ ℓ K)
    (hw : Pairs h p ha K P W)

include hK hw

theorem coordinate_test (v : Index ℓ) :
    Tested limLaw (Probe.conformal h p) (outer h p ha) ((ℓ:ℝ)+1) (W v) := by
  rintro ⟨n,Y,hY⟩ r hr hr'
  filter_upwards [orbit_near hY hr hr'] with q hq
  obtain ⟨ht,hc,hd,hZ⟩ := hq
  have ht' : q.2 ≤ 1 := le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hc
  have he := transmit_exterior h p ha (box_injective hY) (box_radius hY)
    (box_injective hZ) (box_radius hZ) ht hc (reflected_orbit hY ht hd)
  have hf := congrArg P (kernel_orbit hK hY ht ht' hd v)
  rw [← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hf
  change ⟪W v, transmit limLaw scLaw q.1 q.2 (exterior h p ha Y)⟫ =
    q.2 ^ ((ℓ:ℝ)+1) * ⟪W v, exterior h p ha Y⟫
  apply mul_left_cancel₀ (weight_pos Δ (box_radius hZ)).ne'
  rw [← inner_right, he, inner_right, real_inner_comm, hw n _ hZ v,
    real_inner_comm, hw n _ hY v, ← mul_assoc]
  exact hf

theorem coordinate_primary (v : Index ℓ) :
    UniqueCFT.Radial.Primary limLaw scLaw ((ℓ:ℝ)+1) (W v) :=
  primary_of_tested limLaw (Probe.conformal h p) (outer h p ha) (total h p ha)
    (coordinate_test h p ha hK hw v)

theorem coordinate_symmetric : Rank.Symmetric W := by
  intro v π
  apply sub_eq_zero.mp
  apply total h p ha
  rintro ⟨n,Y,hY⟩
  rw [inner_sub_right,outer,hw _ _ hY,hw _ _ hY,
    hK.symmetric n Y (box_injective hY) (fun i => far_ne (box_radius hY i)) v π, sub_self]

theorem coordinate_tracefree : Rank.Tracefree W := by
  intro v i j hij
  apply total h p ha
  rintro ⟨n,Y,hY⟩
  rw [inner_sum,outer]
  simp only [hw _ _ hY, ← map_sum,
    hK.tracefree n Y (box_injective hY) (fun k => far_ne (box_radius hY k)) v i j hij,map_zero]

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.Pairs
#check @StressTensor.IsingIII.PrimaryField.coordinate_test
#check @StressTensor.IsingIII.PrimaryField.coordinate_primary
#check @StressTensor.IsingIII.PrimaryField.coordinate_symmetric
#check @StressTensor.IsingIII.PrimaryField.coordinate_tracefree

#print axioms StressTensor.IsingIII.PrimaryField.Pairs
#print axioms StressTensor.IsingIII.PrimaryField.coordinate_test
#print axioms StressTensor.IsingIII.PrimaryField.coordinate_primary
#print axioms StressTensor.IsingIII.PrimaryField.coordinate_symmetric
#print axioms StressTensor.IsingIII.PrimaryField.coordinate_tracefree
