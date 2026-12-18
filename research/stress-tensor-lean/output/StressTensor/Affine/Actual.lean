module

public import StressTensor.Affine.Noisy
public import StressTensor.Affine.Locality.Estimate

/-! Unconditional cell bounds at the critical lattice law. A single
choice of the second-moment bound controls all bounded real tensor
coefficients, all origins, all sufficiently large odd widths and all
crop radii of at least four widths. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open StressTensor.Ward (noise)
open Locality (RawShrink raw_estimate)

variable (ν : CriticalState) (A : Tensor) {H N l ω δ τ : ℝ}

theorem crop_moment : CropMoment ν A :=
  (raw_estimate ν A one_pos one_pos).cropMoment le_rfl le_rfl

theorem crop_bound : CropBound ν A := (crop_moment ν A).crop

theorem fixed_tail : Locality.Tail ν A := Unit.tail_of_crop (crop_moment ν A)

theorem mass_bound : MassBound ν A :=
  (raw_estimate ν A one_pos one_pos).mass le_rfl le_rfl

theorem actual_size (hr : Unit.Regime l ω δ τ) :
    (profile ν l ω A).Size ν l ω :=
  profile_size hr (mass_bound ν A)

theorem raw_uniform (hH : 0 < H) (hN : 0 ≤ N) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ s : ℕ in atTop, ∀ A : Tensor, (∀ i j, |A i j| ≤ H) →
      RawShrink ν A s 1 1 N B := by
  obtain ⟨l,P,K,C,hK,hC,hs⟩ := Locality.scale ν one_pos one_pos hH hN
  refine ⟨_,Locality.sum_pos hK hC N,?_⟩
  filter_upwards [hs] with s he A hA
  exact he.raw fun y => ⟨(affine_smooth hH.le hA s y).value, Partition.velocity_lipschitz hA y⟩

theorem noisy_mass (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, Odd s → ∀ M : ℝ, 4 ≤ M →
      ∀ (o : Site) (A : Tensor), (∀ i j, |A i j| ≤ H) →
        L2Bound (ν.val.toMeasure.prod (noise (translate o (domain s M))))
          (noisyCell ν s M o A) C := by
  obtain ⟨B,hB,hb⟩ := raw_uniform ν hH (le_refl 0)
  obtain ⟨J,hJ,hj⟩ := noisy_four ν hH.le
  refine ⟨B+J,by positivity,?_⟩
  filter_upwards [hb,hj] with s hs hu ho M hM o A hA
  have h := four_subset s o hM
  have h₁ := (hu ho.pos o A hA).comp (restrictPair_preserving h ν)
  have h₂ := (hs A hA).noisy le_rfl le_rfl ho.pos h (domain_window s o (by linarith : 0 ≤ M))
    (domain_window s o (by norm_num : (0:ℝ) ≤ 4))
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))
  rw [neg_zero,Real.rpow_zero,mul_one] at h₂
  exact (h₂.add h₁).congr (.of_forall fun z => sub_add_cancel _ _)

end StressTensor.Affine
end
