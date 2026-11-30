module

public import NonzeroQFT.JointMeasureDensity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Almost-everywhere uniqueness of separated moment densities. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory Set
open scoped ContDiff

private theorem locallyIntegrableOn_injective_of_test_mul {n : ℕ} {H : Config 2 n → ℝ}
    (hH : ∀ g : Config 2 n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ {x | Function.Injective x} → Integrable (fun x => g x * H x) volume) :
    LocallyIntegrableOn H {x | Function.Injective x} volume := by
  have hopen := isOpen_setOf_injective_config 2 n
  apply (locallyIntegrableOn_iff hopen.isLocallyClosed).2
  intro L hLsub hL
  obtain ⟨V, hV, hLV, hVsub, hVcompact⟩ :=
    exists_open_between_and_isCompact_closure hL hopen hLsub
  obtain ⟨g, hg, _, hgs, hgL⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hL.isClosed hLV
  have hgcompact : HasCompactSupport g := by
    change IsCompact (closure (Function.support g))
    rwa [hgs]
  have hgsub : tsupport g ⊆ {x | Function.Injective x} := by
    change closure (Function.support g) ⊆ _
    rwa [hgs]
  refine (hH g hg hgcompact hgsub).integrableOn.congr ?_
  apply (ae_restrict_iff' hL.measurableSet).2
  exact Eventually.of_forall fun x hx => by simp only [(hgL x).mp hx, one_mul]

/-- Two kernels that represent the same moment on all smooth compact separated tests
agree Lebesgue almost everywhere. -/
theorem ae_eq_of_represents_separatedMoments {M : MomentDistribution} {n : ℕ}
    {H K : Config 2 n → ℝ}
    (hH : ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
      Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
      Integrable (fun x => (H x : ℂ) * f x) volume ∧ M n f = ∫ x, (H x : ℂ) * f x)
    (hK : ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
      Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
      Integrable (fun x => (K x : ℂ) * f x) volume ∧ M n f = ∫ x, (K x : ℂ) * f x) :
    H =ᵐ[volume] K := by
  have htest (g : Config 2 n → ℝ) (hdiff : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g)
      (hsub : tsupport g ⊆ {x | Function.Injective x}) :
      Integrable (fun x => g x * H x) volume ∧ Integrable (fun x => g x * K x) volume ∧
        (∫ x, g x * H x) = ∫ x, g x * K x := by
    let f : Test 2 n := (hsupp.toSchwartzMap hdiff).postcompCLM Complex.ofRealCLM
    have hf (y : Config 2 n) : f y = (g y : ℂ) := rfl
    have hfs : tsupport (f : Config 2 n → ℂ) ⊆ tsupport g :=
      tsupport_comp_subset (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero g
    have hfcompact : HasCompactSupport (f : Config 2 n → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact hsupp ((subset_tsupport f).trans hfs)
    have hfsep : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
      refine Set.disjoint_left.2 ?_
      rintro x hx ⟨i, j, hij, heq⟩
      exact hij (hsub (hfs hx) heq)
    obtain ⟨hHi, hHintegral⟩ := hH f hfcompact hfsep
    obtain ⟨hKi, hKintegral⟩ := hK f hfcompact hfsep
    refine ⟨?_, ?_, Complex.ofReal_injective ?_⟩
    · simpa only [hf, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
        Complex.ofReal_re, mul_comm] using hHi.re
    · simpa only [hf, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
        Complex.ofReal_re, mul_comm] using hKi.re
    · simpa only [hf, ← Complex.ofReal_mul, integral_complex_ofReal, mul_comm] using
        hHintegral.symm.trans hKintegral
  have hlocH : LocallyIntegrableOn H {x | Function.Injective x} volume :=
    locallyIntegrableOn_injective_of_test_mul fun g hg hs hu => (htest g hg hs hu).1
  have hlocK : LocallyIntegrableOn K {x | Function.Injective x} volume :=
    locallyIntegrableOn_injective_of_test_mul fun g hg hs hu => (htest g hg hs hu).2.1
  have hae : ∀ᵐ x ∂(volume : Measure (Config 2 n)), x ∈ {x | Function.Injective x} →
      (H - K) x = 0 := by
    apply (isOpen_setOf_injective_config 2 n).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hlocH.sub hlocK)
    intro g hg hs hu
    obtain ⟨hHi, hKi, heq⟩ := htest g hg hs hu
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub hHi hKi, heq, sub_self]
  filter_upwards [hae, ae_injective_config n] with x hx hinj
  exact sub_eq_zero.mp (hx hinj)

/-- A continuous separated moment density agrees almost everywhere with any measurable
separated density representing the same moment distributions. -/
theorem HasSeparatedMomentDensity.ae_eq_of_hasMeasurableSeparatedDensity
    {M : MomentDistribution} {H K : CorrelationKernel}
    (hH : HasSeparatedMomentDensity M H) (hK : HasMeasurableSeparatedDensity M K)
    {n : ℕ} (hn : 0 < n) (he : Even n) : H n =ᵐ[volume] K n :=
  ae_eq_of_represents_separatedMoments (hH n hn he).2 (hK n).2.2.2

end ConstructiveQFT.Model.Ising3D.ScalingLimit
