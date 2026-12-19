module

public import UniqueCFT.Field.Spectrum.Cone
public import UniqueCFT.Field.Spectrum.Fourier
public import UniqueCFT.Field.Ordered.TailMomentum
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIForwardConeDuality
import OSReconstruction.SCV.DistributionalEOWCutoff

/-! Negative-frequency smearing at a single gap gives support in one
momentum half-space. Euclidean duality and translation into the strict
product cone give the pointwise support condition on all reduced tests,
including noncompact tests and zero gaps. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Spectrum.Cone

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.GNS.Spectrum (jump jointInverse jointInverse_apply smear_multiplier)
open OSReconstruction MeasureTheory FourierTransform Set
open scoped FourierTransform SchwartzMap InnerProductSpace

variable {n : ℕ}

/-- One-dimensional spectral information for each reduced coordinate. -/
def Negative (w : Test 2 n →L[ℂ] ℂ) : Prop :=
  ∀ (i : Fin n) (e : Point 2), e ∈ closedFutureCone 2 →
    ∀ f : 𝓢(ℝ, ℂ), (∀ t : ℝ, 0 ≤ t → f t = 0) → ∀ g : Test 2 n,
      (∫ t : ℝ, 𝓕 f t * w (SchwartzMap.compSubConstCLM ℂ (t • jump i e) g)) = 0

theorem jump_pairing (i : Fin n) (e : Point 2) (p : Config 2 n) :
    ⟪fourierCoordinates 2 n (jump i e), fourierCoordinates 2 n p⟫_ℝ =
      euclideanDot e (p i) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  change ∑ j, ∑ k, ⟪jump i e j k, p j k⟫_ℝ = _
  rw [Finset.sum_eq_single i]
  · simp only [jump, ite_true, Real.inner_apply, euclideanDot]
  · intro j _ hji
    simp [jump, hji]
  · simp

theorem jointInverse_test (p : Config 2 n) (φ : Test 2 n) :
    jointInverse p (fourierTest φ) = φ p := by
  let c := fourierCoordinates 2 n
  let u := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c.symm φ
  have hi : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c.symm (fourierTest φ) = 𝓕 u := by
    change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c.symm
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c (𝓕 u)) = 𝓕 u
    ext x
    simp
  rw [jointInverse_apply, hi, fourierInv_fourier_eq]
  simp [u, c]

theorem negative_cutoff {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Iio 0) :
    ∃ f : 𝓢(ℝ, ℂ), (∀ t : ℝ, 0 ≤ t → f t = 0) ∧ ∀ t ∈ K, f t = 1 := by
  let c := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have hsub : c.symm '' K ⊆ c ⁻¹' Iio 0 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact hs ht
  obtain ⟨χ, hχ, ht⟩ := SCV.exists_schwartz_cutoff_eq_one_on_compact_subset_open
    (hK.image c.symm.continuous) (isOpen_Iio.preimage c.continuous) hsub
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c.symm χ, ?_, ?_⟩
  · intro t ht'
    change χ (c.symm t) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hl : c (c.symm t) < 0 := ht h
    rw [ContinuousLinearEquiv.apply_symm_apply] at hl
    exact ht'.not_gt hl
  intro t h
  exact hχ _ ⟨t, h, rfl⟩

variable (w : Test 2 n →L[ℂ] ℂ)

/-- The frequency test is unchanged when the one-dimensional multiplier
is one on its projected support. -/
theorem multiplier_zero (hw : Negative w) (i : Fin n) (e : Point 2)
    (he : e ∈ closedFutureCone 2) (φ : Test 2 n) (f : 𝓢(ℝ, ℂ))
    (hf : ∀ t : ℝ, 0 ≤ t → f t = 0) (hφ : ∀ p, φ p ≠ 0 → f (euclideanDot e (p i)) = 1) :
    w (fourierTest φ) = 0 := by
  obtain ⟨v, hv, hm⟩ := smear_multiplier (jump i e) f (fourierTest φ)
  have heq : v = φ := by
    apply SchwartzMap.ext
    intro p
    rw [hv, jointInverse_test, jump_pairing]
    by_cases hp : φ p = 0
    · rw [hp, mul_zero]
    rw [hφ p hp, one_mul]
  rw [← heq, hm w]
  exact hw i e he f hf _

abbrev Flat (n : ℕ) := Fin (n * (2 + 1)) → ℝ

/-- Flatten only the input of the frequency distribution. The transform
retains the negative phase and the factor of two pi of the support axiom. -/
def frequency : 𝓢(Flat n, ℂ) →L[ℂ] ℂ :=
  let c := fourierCoordinates 2 n
  let unflat : 𝓢(Flat n, ℂ) →L[ℂ] Test 2 n :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flattenCLEquivReal n (2 + 1))
  w.comp ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c).comp
    ((SchwartzMap.fourierTransformCLM ℂ).comp
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c.symm).comp unflat)))

theorem frequency_apply (ψ : 𝓢(Flat n, ℂ)) :
    frequency w ψ = w (fourierTest (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (flattenCLEquivReal n (2 + 1)) ψ)) := rfl

theorem block_flatten (p : Config 2 n) (i : Fin n) :
    osiiCanonicalFrequencyParticleBlock 2 n (flattenCLEquivReal n (2 + 1) p) i = p i := by
  funext j
  simp [osiiCanonicalFrequencyParticleBlock]

theorem compact_halfspace (hw : Negative w) (i : Fin n) (e : Point 2)
    (he : e ∈ closedFutureCone 2) (ψ : 𝓢(Flat n, ℂ)) (hc : HasCompactSupport (⇑ψ))
    (hs : tsupport (⇑ψ) ⊆ (osiiCanonicalFrequencyForwardPairingHalfspace 2 n i e)ᶜ) :
    frequency w ψ = 0 := by
  let L : Flat n → ℝ := fun p => euclideanDot e (osiiCanonicalFrequencyParticleBlock 2 n p i)
  have hL : Continuous L := by
    unfold L euclideanDot osiiCanonicalFrequencyParticleBlock
    fun_prop
  have hneg : L '' tsupport (⇑ψ) ⊆ Iio 0 := by
    rintro _ ⟨p, hp, rfl⟩
    exact lt_of_not_ge (hs hp)
  obtain ⟨f, hf, hχ⟩ := negative_cutoff (hc.isCompact.image hL) hneg
  rw [frequency_apply]
  refine multiplier_zero w hw i e he _ f hf ?_
  intro p hp
  apply hχ
  refine ⟨flattenCLEquivReal n (2 + 1) p, subset_tsupport _ hp, ?_⟩
  change euclideanDot e
    (osiiCanonicalFrequencyParticleBlock 2 n (flattenCLEquivReal n (2 + 1) p) i) = _
  rw [block_flatten]

theorem frequency_support (hw : Negative w) :
    Distribution.dsupport (frequency w) ⊆ osiiCanonicalFrequencyProductForwardCone 2 n := by
  apply dsupport_subset_osiiCanonicalFrequencyProductForwardCone_of_vanishing
  intro i e he
  have he' : e ∈ closedFutureCone 2 := by
    rw [UniqueCFT.GNS.closedFuture_eq_forward]
    exact ⟨he.2.le, he.1.le⟩
  apply osiiSchwartzDistribution_isVanishingOn_of_compact
  exact compact_halfspace w hw i e he'

/-- In reduced coordinates every nonzero value of the test lies outside
at least one closed future cone. The topological support may meet its boundary. -/
theorem reduced_support (hw : Negative w) (φ : Test 2 n)
    (hφ : ∀ p, φ p ≠ 0 → ∃ i, p i ∉ closedFutureCone 2) :
    w (fourierTest φ) = 0 := by
  let c := flattenCLEquivReal n (2 + 1)
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c.symm φ
  have hz : frequency w ψ = 0 := by
    apply (hasFourierSupportInDualCone_osiiReducedForwardFlatCone_iff
      (d := 2) (k := n) (frequency w)).mp
      (hasFourierSupportInDualCone_osiiReducedForwardFlatCone_of_dsupport_subset
        (frequency_support w hw))
    intro p hp hcone
    obtain ⟨i, hi⟩ := hφ (c.symm p) hp
    rw [UniqueCFT.GNS.closedFuture_eq_forward] at hi
    exact hi (hcone i)
  have he : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ c ψ = φ := by
    ext x
    simp [ψ]
  rw [frequency_apply, he] at hz
  exact hz

#check @Negative
#print axioms Negative
#check @jump_pairing
#print axioms jump_pairing
#check @jointInverse_test
#print axioms jointInverse_test
#check @negative_cutoff
#print axioms negative_cutoff
#check @multiplier_zero
#print axioms multiplier_zero
#check @Flat
#print axioms Flat
#check @frequency
#print axioms frequency
#check @frequency_apply
#print axioms frequency_apply
#check @block_flatten
#print axioms block_flatten
#check @compact_halfspace
#print axioms compact_halfspace
#check @frequency_support
#print axioms frequency_support
#check @reduced_support
#print axioms reduced_support

end StressTensor.IsingIII.RealTime.Spectrum.Cone
end
