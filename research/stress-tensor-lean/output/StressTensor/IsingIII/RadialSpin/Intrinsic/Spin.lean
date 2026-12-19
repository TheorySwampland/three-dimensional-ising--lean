module

public import StressTensor.IsingIII.RadialSpin.Odd.Main
import StressTensor.Shear.Tilt

/-! The spin character of a saturated tensor need not be specified.
Taking its difference with the spin reversal gives an odd primary
family on the same magnetic sphere. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial StressTensor.IsingIII.RadialSpin.Odd
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}

theorem spin_turn {p : NormalizationTest} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (i j : Fin 3) (t : ℝ) (x : Space μ) :
    spin hμ (turn hμ i j t x) = turn hμ i j t (spin hμ x) := by
  apply Subtype.ext
  simp only [turn_apply, spin_val, reflect_val, Shear.reflect_spin]

variable (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha

theorem primary_even (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (J : Rank.Index ℓ → Space (Probe.law η p))
    (hs : Rank.Symmetric J) (ht : Rank.Tracefree J) (hc : Rank.Covariant limitLaw J)
    (hp : ∀ v, UniqueCFT.Radial.Primary limitLaw (Probe.scale h p) ((ℓ:ℝ)+1) (J v))
    (v : Rank.Index ℓ) : UniqueCFT.Radial.Even limitLaw (J v) := by
  let U := fun w => J w - spin limitLaw (J w)
  have hz : U = 0 := by
    refine odd_primary_zero h p ha ℓ hℓ U ?_ ?_ ?_ ?_ ?_
    · intro w σ
      simp only [U, hs w σ]
    · intro w i j hij
      simp only [U, Finset.sum_sub_distrib, ← map_sum, ht w i j hij, map_zero, sub_zero]
    · intro i j hij t w
      simp only [U, map_sub, ← spin_turn, hc i j hij, Rank.rotate, map_sum, map_smul, smul_sub,
        Finset.sum_sub_distrib]
    · intro w
      simp only [U, map_sub, spin_twice, neg_sub]
    exact fun w => (hp w).sub limitLaw ((hp w).spin_primary limitLaw)
  exact (sub_eq_zero.mp (show U v = 0 from congrFun hz v)).symm

end StressTensor.IsingIII.RadialSpin.Intrinsic
