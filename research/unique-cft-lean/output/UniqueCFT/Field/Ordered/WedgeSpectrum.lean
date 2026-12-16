module

public import UniqueCFT.Field.Ordered.TailMomentum
public import UniqueCFT.Field.Spectrum.Minkowski

/-! Vector-valued spectral support for the actual joint GNS test map.
A single diagonal Gram entry suffices. The right block of the doubled
Wightman spectral region has all its tail momenta in the future. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Pair

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open scoped ComplexInnerProductSpace

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)

theorem joint_flat_spectrum (ψ : Test 2 n)
    (hz : ∀ p : Fin (n * (2 + 1)) → ℝ, (∀ i, tailMomentum (flatPoint p) i ∈ closedFutureCone 2) →
      physicsFourierFlatCLM (_root_.flattenSchwartzNPoint (d := 2) ψ) p = 0) :
    h.joint n ψ = 0 := by
  let φ := ψ.conjTensorProduct ψ
  have he : OSReconstruction.unflattenSchwartzNPoint
      (OSReconstruction.flattenSchwartzNPoint (d := 2) φ) = φ := by
    apply SchwartzMap.ext
    intro x
    rw [OSReconstruction.unflattenSchwartzNPoint_apply,
      OSReconstruction.flattenSchwartzNPoint_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hb := rToEFullFrequencyDistribution_boundary (toWightman R) (n + n)
    (OSReconstruction.flattenSchwartzNPoint (d := 2) φ)
  rw [he, toWightman_W] at hb
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [h.inner_joint]
  refine hb.trans (rToEFullFrequencyDistribution_support _ _ _ ?_)
  intro p hp hs
  have hright (i : Fin n) :
      tailMomentum (flatPoint (section43SplitRightFlat 2 n n p)) i ∈ closedFutureCone 2 := by
    rw [tailMomentum_right]
    exact tailMomentum_dual hs.1 _
  apply hp
  change physicsFourierFlatCLM
    (OSReconstruction.flattenSchwartzNPoint (d := 2) (ψ.conjTensorProduct ψ)) p = 0
  rw [flatten_conjTensorProduct_eq_reindex_tensor, physicsFourierFlatCLM_reindex_tensorProduct_apply]
  exact mul_eq_zero_of_right _ (hz _ hright)

theorem joint_spectrum (ψ : Test 2 n)
    (hz : ∀ p : Config 2 n, (∀ i, tailMomentum p i ∈ closedFutureCone 2) →
      (∫ x, ψ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) = 0) :
    h.joint n ψ = 0 := by
  refine h.joint_flat_spectrum ψ fun p hp => ?_
  rw [physicsFourier_integral]
  exact hz _ hp

end UniqueCFT.GNS.Spectrum.Wick.Pair
end
