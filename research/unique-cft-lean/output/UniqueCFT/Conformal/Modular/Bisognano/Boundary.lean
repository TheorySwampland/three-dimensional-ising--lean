module

public import UniqueCFT.Conformal.Modular.Bisognano.BoundaryIntegral

/-! Identifying both strip boundary vectors of the wedge boost.
The Fourier representative may be arbitrary outside the forward
spectral region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom QFTModel.Ising3D Diamond GNS.Spectrum GNS.Spectrum.Wick
open scoped Real

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)

/-- Equality on forward frequencies is enough for equality of the
joint vacuum vectors. -/
theorem joint_congr (φ ψ : Test 2 n)
    (he : ∀ p : Config 2 n, (∀ i, GNS.tailMomentum p i ∈ closedFutureCone 2) →
      (∫ x, φ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) =
      ∫ x, ψ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) :
    h.joint n φ = h.joint n ψ := by
  rw [← sub_eq_zero, ← map_sub]
  apply h.joint_flat_spectrum
  intro p hp
  rw [map_sub, map_sub, sub_apply, GNS.physicsFourier_integral,
    GNS.physicsFourier_integral, sub_eq_zero]
  exact he _ hp

theorem joint_lower (u : GNS.WedgeWord n) (t : ℝ) (φ : Test 2 n)
    (hz : ∀ p : Config 2 n, (∀ i, GNS.tailMomentum p i ∈ closedFutureCone 2) →
      (∫ x, φ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) =
        kernel u t p) :
    h.joint n φ = (boostGroup R 0).U t (u.vector R) := by
  refine (joint_congr h φ (wordTest (boostTest 0 t ∘ u.f))
    (fun p hp => (hz p hp).trans (kernel_lower u t p).symm)).trans ?_
  rw [h.joint_ofFn _ _ (wordTest_apply _), GNS.WedgeWord.vector, boostGroup_vector, List.map_ofFn]

theorem joint_upper (u : GNS.WedgeWord n) (t : ℝ) (φ : Test 2 n)
    (hz : ∀ p : Config 2 n, (∀ i, GNS.tailMomentum p i ∈ closedFutureCone 2) →
      (∫ x, φ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) =
        kernel u ((t : ℂ) + π * Complex.I) p) :
    h.joint n φ = reflectionMap R ((boostGroup R 0).U t (u.vector R)) := by
  refine (joint_congr h φ (wordTest (reflectionTest ∘ boostTest 0 t ∘ u.f))
    (fun p hp => (hz p hp).trans (kernel_upper u t p).symm)).trans ?_
  rw [h.joint_ofFn _ _ (wordTest_apply _), GNS.WedgeWord.vector, boostGroup_vector,
    reflectionMap_vector, List.map_ofFn, List.map_ofFn]

end UniqueCFT.Modular.Bisognano
end
