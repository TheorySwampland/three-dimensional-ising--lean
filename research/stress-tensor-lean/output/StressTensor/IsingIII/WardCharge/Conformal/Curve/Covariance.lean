module

public import StressTensor.IsingIII.WardCharge.Conformal.Curve.Weight
public import StressTensor.IsingIII.WardCharge.Conformal.Curve.Jet
import StressTensor.Primary.Motion

/-! Transport a separated product under a finite special conformal map.
The realization supplies both similarities and unit inversion. The
positive denominator condition is imposed only at the insertions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal.Curve

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open UniqueCFT (specialDenom specialMap sqLength radius_sq sqLength_pos)
open UniqueCFT.Observation (localFrame localFrame_mulVec)
open UniqueCFT.Kelvin (inv)
open scoped Topology

variable {k m : ℕ} {Δ : ℝ} {K : MixedKernel} {b : Point 2}
    {x : Config 2 k} {y : Config 2 m}

theorem special_separated (hs : IsSeparated x y)
    (hx : ∀ i, 0 < specialDenom b (x i)) (hy : ∀ j, 0 < specialDenom b (y j)) :
    IsSeparated (specialMap b ∘ x) (specialMap b ∘ y) := by
  obtain ⟨h₁,h₂,h₃⟩ := separated_iff.mp hs
  exact separated_iff.mpr
    ⟨fun i j he => h₁ (UniqueCFT.specialMap_injective (hx i) (hx j) he),
     fun i j he => h₂ (UniqueCFT.specialMap_injective (hy i) (hy j) he),
     fun i j he => h₃ i j (UniqueCFT.specialMap_injective (hx i) (hy j) he)⟩

private theorem translate (hp : IsPrimary Δ K) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (b : Point 2) :
    K k m (offset b ∘ x) (offset b ∘ y) A = K k m x y A := by
  have h : Primary.Similar Δ K k := fun {_} _ _ hsep A => (hp k _ _ _ hsep A).1
  simpa only [offset, Function.comp_def, sub_eq_add_neg] using h.translate hs A (-inv b)

private theorem invert (hp : IsPrimary Δ K) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) :
    K k m (inv ∘ x) (inv ∘ y) (fun i => transform (inversionMatrix (x i)) (A i)) =
      ((∏ i, radius (x i) ^ 6) * (∏ j, radius (y j) ^ (2 * Δ))) * K k m x y A :=
  (hp k m x y hs A).2 hx hy

theorem special_covariance (hp : IsPrimary Δ K) (hs : IsSeparated x y) (A : Fin k → Tensor)
    (hx : ∀ i, 0 < specialDenom b (x i)) (hy : ∀ j, 0 < specialDenom b (y j)) :
    K k m (specialMap b ∘ x) (specialMap b ∘ y) (fun i => transform (localFrame b (x i)) (A i)) =
      weight Δ x y (specialDenom b) * K k m x y A := by
  by_cases hb : b = 0
  · simp [hb, Function.comp_def, special_zero, frame_zero, TwoPoint.transform_id, weight, denom_zero]
  have hs' := Primary.separated_map hs (g := offset b)
    (fun _ _ h => sub_left_inj.mp h)
  have h₀ := invert hp hs' A (fun i => offset_ne hb (hx i)) (fun j => offset_ne hb (hy j))
  rw [translate hp hs A b] at h₀
  have hs'' := Primary.separated_map hs' UniqueCFT.Kelvin.inv_bijective.1
  have h₁ := (hp k m _ _ hs''
    (fun i => transform (inversionMatrix ((offset b ∘ x) i)) (A i))).1
    (inversionMatrix b) (-inv b) (sqLength b)⁻¹
    (TwoPoint.reflection_orthogonal hb) (inv_pos.mpr (sqLength_pos hb))
  rw [h₀, ← mul_assoc] at h₁
  simp only [Function.comp_def, fun i => map_eq hb (hx i), fun j => map_eq hb (hy j),
    fun i => frame_eq hb (hx i), weight_offset Δ x y hb]
  simpa only [Function.comp_apply, TwoPoint.transform_comp] using h₁

end StressTensor.IsingIII.WardCharge.Conformal.Curve
end
