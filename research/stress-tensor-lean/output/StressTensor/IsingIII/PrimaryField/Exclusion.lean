module

public import StressTensor.IsingIII.PrimaryField.Coordinate
public import StressTensor.IsingIII.PrimaryField.Polarization
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Coordinates
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Motion.Main
public import StressTensor.IsingIII.EvenCurrent.Main

/-! The real and imaginary coordinates separately satisfy the actual
magnetic radial hypotheses. The full-sector primary exclusion thus
applies without a reality, parity or spin-flip assumption. -/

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

section Coordinate

variable {P : ℂ →L[ℝ] ℝ} {W : Index ℓ → Space (Probe.law η p)}
    (hK : IsPrimaryKernel Δ ℓ K) (hw : Pairs h p ha K P W)

include hK hw

theorem coordinate_turn : Rank.Covariant limLaw W := by
  refine turns_of_tests limLaw (Probe.conformal h p) (outer h p ha)
    (total h p ha) (fun v => (coordinate_primary h p ha hK hw v).mode) ?_
  rintro ⟨n,Y,hY⟩ i j hij
  filter_upwards [box_turn hY i j] with t ht v
  have he := hK.rotation n _ (box_injective hY) (fun a => far_ne (box_radius hY a))
    (Primary.Frame.rotation i j t) (Primary.Frame.rotation_orthogonal i j t)
    (rotation_det hij.ne t) v
  simp only [Primary.Frame.rotation_apply] at he
  rw [outer,hw _ _ hY, he,map_sum,← exterior_turn h p ha (box_injective hY) (box_radius hY),
    mix,inner_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [inner_right,hw _ _ ht,← Complex.real_smul,map_smul,smul_eq_mul]

theorem coordinate_zero (hℓ : 3 ≤ ℓ) : W = 0 :=
  EvenCurrent.primary_zero h p ha ℓ hℓ W (coordinate_symmetric h p ha hK hw)
    (coordinate_tracefree h p ha hK hw) (coordinate_turn h p ha hK hw)
    (coordinate_primary h p ha hK hw)

end Coordinate

open scoped InnerProductSpace

/-- One complex sphere vector per Cartesian component. -/
def Observes (K : Kernel ℓ) (B : Index ℓ → Sphere law) : Prop :=
  ∀ n, ∀ Y ∈ box n, ∀ v, ⟪embed (exterior h p ha Y),B v⟫_ℂ = K n v Y

theorem observed_zero {B : Index ℓ → Sphere (Probe.law η p)}
    (hℓ : 3 ≤ ℓ) (hK : IsPrimaryKernel Δ ℓ K) (hb : Observes h p ha K B) : B = 0 := by
  have hr : Pairs h p ha K Complex.reCLM (fun v => re (B v)) := by
    intro n Y hY v
    rw [← embed_pair_re, hb n Y hY v]
    rfl
  have hi : Pairs h p ha K Complex.imCLM (fun v => im (B v)) := by
    intro n Y hY v
    rw [← embed_pair_im, hb n Y hY v]
    rfl
  funext v
  change B v = 0
  apply sphere_ext
  · rw [map_zero]
    exact congrFun (coordinate_zero h p ha hK hr hℓ) v
  · rw [map_zero]
    exact congrFun (coordinate_zero h p ha hK hi hℓ) v

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.coordinate_turn
#check @StressTensor.IsingIII.PrimaryField.coordinate_zero
#check @StressTensor.IsingIII.PrimaryField.Observes
#check @StressTensor.IsingIII.PrimaryField.observed_zero

#print axioms StressTensor.IsingIII.PrimaryField.coordinate_turn
#print axioms StressTensor.IsingIII.PrimaryField.coordinate_zero
#print axioms StressTensor.IsingIII.PrimaryField.Observes
#print axioms StressTensor.IsingIII.PrimaryField.observed_zero
