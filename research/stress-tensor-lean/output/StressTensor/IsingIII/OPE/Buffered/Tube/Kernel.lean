module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Vector
public import StressTensor.IsingIII.OPE.Buffered.Tube.Vector.Analytic
public import StressTensor.IsingIII.OPE.Buffered.Tube.Split
public import StressTensor.IsingIII.OPE.Buffered.Tube.Phase
public import UniqueCFT.Field.Ordered.WedgeBoundary
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43SpectralFactorization

/-! The Fourier convention for vacuum words on a common Hilbert space.
The only input here is a continuous linear distribution, with no
uniform operator bound or covariance assumption on the letters. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Momentum (n : ℕ) := Fin (n * (2+1)) → ℝ
abbrev Position (n : ℕ) := Fin n → Fin (2+1) → ℂ

/-- Inverse transform of a momentum test in the physical convention. -/
def test (n : ℕ) : SchwartzMap (Momentum n) ℂ →L[ℂ] Test 2 n :=
  (OSReconstruction.unflattenSchwartzNPoint (d := 2)).comp physicsFourierFlatInvCLM

theorem test_fourier (f : SchwartzMap (Momentum n) ℂ) :
    physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) (test n f)) = f := by
  have h : OSReconstruction.flattenSchwartzNPoint (d := 2) (test n f) =
      physicsFourierFlatInvCLM f := by
    apply SchwartzMap.ext
    intro x
    change physicsFourierFlatInvCLM f ((flattenCLEquivReal n (2+1))
      ((flattenCLEquivReal n (2+1)).symm x)) = physicsFourierFlatInvCLM f x
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [h, physicsFourierFlatCLM_inv_right]

/-- The frequency-side pairing of two blocks, with the adjoint on
the first word. -/
def productTest (f : SchwartzMap (Momentum n) ℂ) (g : SchwartzMap (Momentum m) ℂ) :
    SchwartzMap (Momentum (n+m)) ℂ :=
  physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2)
    ((test n f).conjTensorProduct (test m g)))

theorem productTest_apply (f : SchwartzMap (Momentum n) ℂ) (g : SchwartzMap (Momentum m) ℂ)
    (p : Momentum (n+m)) :
    productTest f g p =
      conj (f (section43NegRevFlat 2 n (section43SplitLeftFlat 2 n m p))) *
        g (section43SplitRightFlat 2 n m p) := by
  rw [productTest, flatten_conjTensorProduct_eq_reindex_tensor,
    physicsFourierFlatCLM_reindex_tensorProduct_apply, physicsFourierFlatCLM_borchersConj_apply,
    test_fourier, test_fourier]
  rfl

theorem productTest_apply_distribution (W : Test 2 (n+m) →L[ℂ] ℂ)
    (f : SchwartzMap (Momentum n) ℂ) (g : SchwartzMap (Momentum m) ℂ) :
    osiiCanonicalFrequencyDistribution W (productTest f g) =
      W ((test n f).conjTensorProduct (test m g)) := by
  rw [productTest, osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM]
  let F := (test n f).conjTensorProduct (test m g)
  change W (OSReconstruction.unflattenSchwartzNPoint (d := 2)
    (OSReconstruction.flattenSchwartzNPoint (d := 2) F)) = W F
  apply congrArg W
  apply SchwartzMap.ext
  intro x
  change F ((flattenCLEquivReal (n+m) (2+1)).symm
    ((flattenCLEquivReal (n+m) (2+1)) x)) = F x
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Spectral support of a vector distribution follows from the
doubled vacuum distribution. One tests the squared Hilbert norm. -/
theorem vector_support (V : Test 2 n →L[ℂ] H) (W : Test 2 (n+n) →L[ℂ] ℂ)
    (hW : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+n))
      (osiiCanonicalFrequencyDistribution W))
    (hgram : ∀ F G, ⟪V F,V G⟫_ℂ = W (F.conjTensorProduct G)) (u : H) :
    HasFourierSupportInDualCone (ForwardConeFlat 2 n) ((innerSL ℂ u).comp (V.comp (test n))) := by
  intro f hf
  have hz : V (test n f) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [hgram, ← productTest_apply_distribution]
    apply hW
    intro p hp hregion
    apply hp
    rw [productTest_apply, show f (section43SplitRightFlat 2 n n p) = 0 by
      by_contra hne
      exact hf _ hne (split_spectrum (n := n) (m := n) hregion).2, mul_zero]
  change ⟪u,V (test n f)⟫_ℂ = 0
  rw [hz,inner_zero_right]

#check @physicsFourierFlatCLM_inv_right
#check @productTest_apply
#print axioms productTest_apply
#check @productTest_apply_distribution
#print axioms productTest_apply_distribution
#check @vector_support
#print axioms vector_support

end StressTensor.IsingIII.OPE.Buffered.Tube
end
