module

public import QFTInfra.WightmanAxiom.JointField
public import UniqueCFT.Field.Ordered.TailMomentum
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalReducedSchwinger

/-! The full momentum support factors each ordered distribution through
basepoint integration. The remaining momenta are the proper cumulative
tails, with the same positive Fourier rescaling at every arity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Spectrum.Reduction

open OSReconstruction QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom

#check @JointSpectralSupport
#check @HasFourierSupportIn
#check @UniqueCFT.GNS.tailMomentum_dual
#check @UniqueCFT.GNS.tailMomentum_flat
#check @osiiReducedToFullMomentumCLM_apply
#check @section43ReducedPhysicsFrequencyZeroHead_rawCumulative
#check @osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM
#check @osiiFullFrequencyRestriction_physicsFourier
#check @osiiFullFrequencyRestriction_apply
#check @physicsFourierFlatCLM_flattenSchwartzNPoint_fourierTransform
#check @OSIIChapterV.diffVarReduction_reducedTestLift
#check @BHW.normalizedCutoffOfBump

variable {k : ℕ}

/-- The zeroth tail is the vanishing total momentum. The other tails
give all the momenta needed to evaluate a reduced test. -/
theorem momentum {p : Fin ((k + 1) * (2 + 1)) → ℝ}
    (hp : p ∈ section43WightmanSpectralRegion 2 (k + 1)) :
    ∃ q : Config 2 k, (∀ j, q j ∈ closedFutureCone 2) ∧
      osiiReducedToFullMomentumCLM 2 k (flattenCLEquivReal k (2 + 1) q) = p := by
  let q : Config 2 k := fun j => section43RawCumulativeTailMomentumCLE 2 (k+1) p j.succ
  refine ⟨q,?_,?_⟩
  · intro j
    have h := UniqueCFT.GNS.tailMomentum_dual hp.1 j.succ
    rw [UniqueCFT.GNS.tailMomentum_flat] at h
    exact h
  · apply (section43RawCumulativeTailMomentumCLE 2 (k+1)).injective
    rw [osiiReducedToFullMomentumCLM_apply, section43ReducedPhysicsFrequencyZeroHead_rawCumulative,
      ContinuousLinearEquiv.symm_apply_apply]
    funext i
    refine Fin.cases ?_ ?_ i
    · funext μ
      have ht : section43TotalMomentumFlat 2 (k+1) p = 0 := hp.2
      simpa [section43RawCumulativeTailMomentumCLE_apply, section43TotalMomentumFlat] using
        (congrFun ht μ).symm
    · intro j
      rfl

theorem canonical_eval (T : Test 2 k →L[ℂ] ℂ) (f : Test 2 k) :
    osiiCanonicalFrequencyDistribution T
      (physicsFourierFlatCLM (_root_.flattenSchwartzNPoint (d := 2) f)) = T f := by
  rw [osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM]
  change T (OSReconstruction.unflattenSchwartzNPoint (d := 2)
    (_root_.flattenSchwartzNPoint (d := 2) f)) = T f
  congr 1
  apply SchwartzMap.ext
  intro x
  change f ((flattenCLEquivReal k (2 + 1)).symm (flattenCLEquivReal k (2 + 1) x)) = f x
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem physics_fourier_test (φ : Test 2 k) (q : Config 2 k) :
    physicsFourierFlatCLM (_root_.flattenSchwartzNPoint (d := 2) (fourierTest φ))
      (flattenCLEquivReal k (2 + 1) q) = φ ((1 / (2 * Real.pi) : ℝ) • q) := by
  refine (physicsFourierFlatCLM_flattenSchwartzNPoint_fourierTransform
    (d := 2) (n := k) φ (flattenCLEquivReal k (2 + 1) q)).trans ?_
  change φ ((flattenCLEquivReal k (2 + 1)).symm
    ((1 / (2 * Real.pi) : ℝ) • flattenCLEquivReal k (2 + 1) q)) = _
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]

theorem future_smul {x : Point 2} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ closedFutureCone 2) :
    r • x ∈ closedFutureCone 2 := by
  refine ⟨mul_nonneg hr hx.1,?_⟩
  have he : square (r • x) = r * (r * square x) := by
    rw [square, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, square]
    rfl
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos hr (mul_nonpos_of_nonneg_of_nonpos hr hx.2)

variable {T : Test 2 (k+1) →L[ℂ] ℂ}

/-- Pointwise vanishing on the proper tails suffices for the full
distribution, by restriction of the Fourier transform to total momentum zero. -/
theorem vanish (hT : HasFourierSupportIn (section43WightmanSpectralRegion 2 (k+1))
      (osiiCanonicalFrequencyDistribution T))
    {f : Test 2 (k+1)} (hf : ∀ q : Config 2 k, (∀ j, q j ∈ closedFutureCone 2) →
      physicsFourierFlatCLM (_root_.flattenSchwartzNPoint (d := 2) (diffVarReduction 2 k f))
        (flattenCLEquivReal k (2 + 1) q) = 0) : T f = 0 := by
  rw [← canonical_eval T f]
  apply hT
  intro p hp hs
  obtain ⟨q,hq,he⟩ := momentum hs
  have hz := hf q hq
  rw [← osiiFullFrequencyRestriction_physicsFourier, osiiFullFrequencyRestriction_apply,he] at hz
  exact hp hz

def reduced (χ : BHW.NormalizedBasepointCutoff 2) (T : Test 2 (k+1) →L[ℂ] ℂ) :
    Test 2 k →L[ℂ] ℂ :=
  T.comp (BHW.reducedTestLift k 2 χ.toSchwartz)

theorem factors (hT : HasFourierSupportIn (section43WightmanSpectralRegion 2 (k+1))
      (osiiCanonicalFrequencyDistribution T))
    (χ : BHW.NormalizedBasepointCutoff 2) (f : Test 2 (k+1)) :
    T f = reduced χ T (diffVarReduction 2 k f) := by
  change T f = T (BHW.reducedTestLift k 2 χ.toSchwartz (diffVarReduction 2 k f))
  rw [← sub_eq_zero, ← map_sub]
  apply vanish hT
  intro q _
  rw [map_sub, OSIIChapterV.diffVarReduction_reducedTestLift, sub_self, map_zero, map_zero]
  rfl

theorem reduced_independent (hT : HasFourierSupportIn (section43WightmanSpectralRegion 2 (k+1))
      (osiiCanonicalFrequencyDistribution T))
    (χ ψ : BHW.NormalizedBasepointCutoff 2) : reduced χ T = reduced ψ T := by
  apply ContinuousLinearMap.ext
  intro φ
  have h := factors hT ψ (BHW.reducedTestLift k 2 χ.toSchwartz φ)
  rw [OSIIChapterV.diffVarReduction_reducedTestLift] at h
  exact h

theorem reduced_spectrum (hT : HasFourierSupportIn (section43WightmanSpectralRegion 2 (k+1))
      (osiiCanonicalFrequencyDistribution T))
    (χ : BHW.NormalizedBasepointCutoff 2)
    (φ : Test 2 k) (hφ : ∀ q, φ q ≠ 0 → ∃ j, q j ∉ closedFutureCone 2) :
    reduced χ T (fourierTest φ) = 0 := by
  change T (BHW.reducedTestLift k 2 χ.toSchwartz (fourierTest φ)) = 0
  apply vanish hT
  intro q hq
  rw [OSIIChapterV.diffVarReduction_reducedTestLift, physics_fourier_test]
  by_contra h
  obtain ⟨j,hj⟩ := hφ _ h
  exact hj (future_smul (r := 1 / (2 * Real.pi)) (by positivity) (hq j))

/-- Positive full-frequency support for each ordered label list implies
the joint spectral axiom, including the case of zero differences. -/
theorem joint_spectral_support {Label : Type*} {W : JointDistribution 2 Label}
    (hs : ∀ n l, HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
      (osiiCanonicalFrequencyDistribution (W n l))) : JointSpectralSupport W := by
  intro k l
  let χ := BHW.normalizedCutoffOfBump 2
  refine ⟨reduced χ (W (k+1) l),?_,reduced_spectrum (hs (k+1) l) χ⟩
  exact fun f => ⟨diffVarReduction 2 k f,fun _ => rfl,factors (hs (k+1) l) χ f⟩

#check @momentum
#print axioms momentum
#check @canonical_eval
#print axioms canonical_eval
#check @physics_fourier_test
#print axioms physics_fourier_test
#check @future_smul
#print axioms future_smul
#check @vanish
#print axioms vanish
#check @reduced
#print axioms reduced
#check @factors
#print axioms factors
#check @reduced_independent
#print axioms reduced_independent
#check @reduced_spectrum
#print axioms reduced_spectrum
#check @joint_spectral_support
#print axioms joint_spectral_support

end StressTensor.IsingIII.RealTime.Spectrum.Reduction
end
