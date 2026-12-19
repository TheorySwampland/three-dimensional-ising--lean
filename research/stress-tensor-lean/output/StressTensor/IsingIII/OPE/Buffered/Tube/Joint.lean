module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Distribution
public import StressTensor.IsingIII.OPE.Buffered.Tube.Kernel
public import StressTensor.IsingIII.OPE.Buffered.Tube.Word
public import StressTensor.IsingIII.OPE.Buffered.Tube.Spectrum
import IsingI.Cluster

/-! Vacuum vectors of joint fields as Hilbert-valued tempered
distributions. A separate Gram identity is used for each pair of
component lists. No bound uniform in the labels is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTModel.Ising3D

variable [CompleteSpace H] {Label : Type*} {J : JointField 2 H Label}
    {W : JointDistribution 2 Label} (hJ : J.IsRegular) (hW : J.Represents W)

/-- The joint distribution extends every product of real tests. -/
def distribution (l : Fin n → Label) : Test 2 n →L[ℂ] H :=
  (existsUnique_joint (fun f => J.wordVector l (fun i => JointField.complexify (f i)))
    (W (n+n) (pairLabels J l l)) (real_word_gram hJ hW l l)).exists.choose

theorem distribution_real (l : Fin n → Label) (f : Fin n → RealTest) (F : Test 2 n)
    (hF : ∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) :
    distribution hJ hW l F = J.wordVector l (fun i => JointField.complexify (f i)) :=
  (existsUnique_joint (fun g => J.wordVector l (fun i => JointField.complexify (g i)))
    (W (n+n) (pairLabels J l l)) (real_word_gram hJ hW l l)).exists.choose_spec f F hF

theorem distribution_gram (l : Fin n → Label) (k : Fin m → Label)
    (F : Test 2 n) (G : Test 2 m) :
    ⟪distribution hJ hW l F, distribution hJ hW k G⟫_ℂ =
      W (n + m) (pairLabels J l k) (F.conjTensorProduct G) := by
  refine joint_gram _ _ _ ?_ F G
  intro f g A B hA hB
  rw [distribution_real hJ hW l f A hA, distribution_real hJ hW k g B hB]
  exact real_word_gram hJ hW l k f g A B hA hB

/-- The same distribution recovers products of arbitrary complex tests.
Orthogonality to all real products gives orthogonality to the range of
the extension, and the diagonal Gram identity removes the orthogonal part. -/
theorem distribution_word (l : Fin n → Label) (f : Fin n → SchwartzMap (Point 2) ℂ)
    (F : Test 2 n) (hF : ∀ x, F x = ∏ i, f i (x i)) :
    distribution hJ hW l F = J.wordVector l f := by
  let V := distribution hJ hW l
  let u := J.wordVector l f
  let L := (innerSL ℂ (u - V F)).comp V
  have hz : F ∈ LinearMap.ker L.toLinearMap := by
    refine (ContinuousLinearMap.isClosed_ker L).closure_subset_iff.mpr ?_
      (IsingI.schwartzTensorDensity n F)
    apply Submodule.span_le.mpr
    rintro G ⟨g,hg⟩
    change ⟪J.wordVector l f - distribution hJ hW l F, distribution hJ hW l G⟫_ℂ = 0
    rw [inner_sub_left, distribution_gram, distribution_real hJ hW l g G hg]
    apply sub_eq_zero.mpr
    refine word_gram hJ hW l l f _ F G hF ?_
    intro x
    rw [hg, Complex.ofReal_prod]
    rfl
  change ⟪u - V F, V F⟫_ℂ = 0 at hz
  rw [inner_sub_left] at hz
  have h₁ := sub_eq_zero.mp hz
  have h₂ := congrArg (starRingEnd ℂ) h₁
  rw [inner_conj_symm, inner_conj_symm] at h₂
  have h₃ : ⟪u,u⟫_ℂ = ⟪V F,V F⟫_ℂ :=
    (word_gram hJ hW l l f f F F hF hF).trans (distribution_gram hJ hW l l F F).symm
  change V F = u
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h₁, h₂, h₃, sub_self]

theorem distribution_support (hs : JointSpectralSupport W) (l : Fin n → Label) (u : H) :
    HasFourierSupportInDualCone (ForwardConeFlat 2 n)
      ((innerSL ℂ u).comp ((distribution hJ hW l).comp (test n))) :=
  vector_support _ _ (joint_spectrum hs _ _) (distribution_gram hJ hW l l) u

#check @distribution_real
#print axioms distribution_real
#check @distribution_gram
#print axioms distribution_gram
#check @distribution_word
#print axioms distribution_word
#check @distribution_support
#print axioms distribution_support

end StressTensor.IsingIII.OPE.Buffered.Tube
end
