module

public import NonzeroQFT.AngularVolume
public import NonzeroQFT.OSAnalysis

import NonzeroQFT.AngularDensityUniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! From separated densities and moment symmetries to pointwise rotation identities. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Function Set

/-- Positive even moments restricted to compact tests away from coincidences are
represented by densities continuous on the separated configurations. -/
def HasSeparatedMomentDensity (M : MomentDistribution) (K : CorrelationKernel) : Prop :=
  ∀ n, 0 < n → Even n → ContinuousOn (K n) {x | Injective x} ∧
    ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
      Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
      Integrable (fun x => (K n x : ℂ) * f x) volume ∧ M n f = ∫ x, (K n x : ℂ) * f x

/-- Simultaneous orthogonal pullback preserves compact separated test support. -/
theorem rotationTestCLM_compact_separated {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) {f : Test 2 n} (hcomp : HasCompactSupport (f : Config 2 n → ℂ))
    (hsep : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n)) :
    HasCompactSupport (rotationTestCLM Q hQ f : Config 2 n → ℂ) ∧
      Disjoint (tsupport (rotationTestCLM Q hQ f : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
  let R := rotationConfigEquiv (n := n) Q hQ
  change HasCompactSupport ((f : Config 2 n → ℂ) ∘ R.toHomeomorph) ∧
    Disjoint (tsupport ((f : Config 2 n → ℂ) ∘ R.toHomeomorph)) (coincidenceLocus 2 n)
  refine ⟨hcomp.comp_homeomorph _, ?_⟩
  rw [tsupport_comp_eq_preimage _ R.toHomeomorph]
  exact Set.disjoint_left.2 fun x hx hd => (Set.disjoint_left.1 hsep) hx
    ((rotationConfigEquiv_mem_coincidenceLocus Q hQ x).2 hd)

/-- A measure-preserving rotation of a separated test transfers to the inverse rotation of
the density. -/
theorem HasSeparatedMomentDensity.rotated_integral
    {M : MomentDistribution} {K : CorrelationKernel} (h : HasSeparatedMomentDensity M K)
    {n : ℕ} (hn : 0 < n) (he : Even n) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (f : Test 2 n) (hcomp : HasCompactSupport (f : Config 2 n → ℂ))
    (hsep : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n)) :
    Integrable (fun x => (K n ((rotationConfigEquiv Q hQ).symm x) : ℂ) * f x) volume ∧
      M n (rotationTestCLM Q hQ f) =
        ∫ x, (K n ((rotationConfigEquiv Q hQ).symm x) : ℂ) * f x := by
  let R := rotationConfigEquiv (n := n) Q hQ
  have hR : MeasurePreserving R.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_rotationConfigEquiv Q hQ
  obtain ⟨hcR, hsR⟩ := rotationTestCLM_compact_separated Q hQ hcomp hsep
  obtain ⟨hi, hM⟩ := (h n hn he).2 (rotationTestCLM Q hQ f) hcR hsR
  have hi' : Integrable (fun x => (K n x : ℂ) * f (R x)) volume := hi
  refine ⟨?_, ?_⟩
  · change Integrable (fun x => (K n (R.symm x) : ℂ) * f x) volume
    simpa only [Function.comp_def, Homeomorph.toMeasurableEquiv_symm_coe,
        ContinuousLinearEquiv.coe_symm_toHomeomorph,
        R.apply_symm_apply] using hR.symm.integrable_comp_of_integrable hi'
  · calc
      M n (rotationTestCLM Q hQ f) = ∫ x, (K n x : ℂ) * f (R x) := hM
      _ = ∫ x, (K n (R.symm x) : ℂ) * f x := by
        simpa only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
            R.symm_apply_apply] using hR.integral_comp' (fun x => (K n (R.symm x) : ℂ) * f x)

/-- Equality on separated Schwartz tests identifies continuous densities at each separated
configuration. -/
theorem HasSeparatedMomentDensity.density_rotation_invariant
    {M : MomentDistribution} {K : CorrelationKernel} (h : HasSeparatedMomentDensity M K)
    {n : ℕ} (hn : 0 < n) (he : Even n)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hM : ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
      Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
      M n (rotationTestCLM Q hQ f) = M n f)
    {x : Config 2 n} (hx : Injective x) :
    K n (rotationConfigEquiv Q hQ x) = K n x := by
  let R := rotationConfigEquiv (n := n) Q hQ
  let S : Set (Config 2 n) := {x | Injective x}
  obtain ⟨hc, hrep⟩ := h n hn he
  have hopen : IsOpen S := isOpen_setOf_injective_config 2 n
  have hcR : ContinuousOn (K n ∘ R.symm) S :=
    hc.comp R.symm.continuous.continuousOn
      (fun y hy => (rotationPointEquiv Q hQ).symm.injective.comp hy)
  have hae : ∀ᵐ y ∂(volume : Measure (Config 2 n)), y ∈ S →
      ((K n ∘ R.symm) - K n) y = 0 := by
    apply hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hcR.sub hc).locallyIntegrableOn hopen.measurableSet)
    intro g hdiff hsupp hsub
    let f : Test 2 n := SchwartzMap.postcompCLM Complex.ofRealCLM (hsupp.toSchwartzMap hdiff)
    have hf (y : Config 2 n) : f y = (g y : ℂ) := rfl
    have hfs : tsupport (f : Config 2 n → ℂ) ⊆ tsupport g :=
      tsupport_comp_subset (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero g
    have hfcomp : HasCompactSupport (f : Config 2 n → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact hsupp ((subset_tsupport _).trans hfs)
    have hfsep : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨i, j, hij, heq⟩
      exact hij (hsub (hfs hy) heq)
    obtain ⟨hi, hI⟩ := hrep f hfcomp hfsep
    obtain ⟨hiR, hIR⟩ := h.rotated_integral hn he Q hQ f hfcomp hfsep
    have hIR' : (∫ y, (K n (R.symm y) : ℂ) * f y) = ∫ y, (K n y : ℂ) * f y :=
      hIR.symm.trans ((hM f hfcomp hfsep).trans hI)
    have hreal : (∫ y, g y * K n (R.symm y)) = ∫ y, g y * K n y := by
      apply Complex.ofReal_injective
      simpa only [hf, ← Complex.ofReal_mul, integral_complex_ofReal, mul_comm] using hIR'
    have hxi : Integrable (fun y => g y * K n y) volume := by
      simpa only [hf, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
        Complex.ofReal_re, mul_comm] using hi.re
    have hxiR : Integrable (fun y => g y * K n (R.symm y)) volume := by
      simpa only [R, hf, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
        Complex.ofReal_re, mul_comm] using hiR.re
    simp only [Pi.sub_apply, Function.comp_apply, smul_eq_mul, mul_sub]
    rw [integral_sub hxiR hxi, hreal, sub_self]
  have heq : (K n ∘ R.symm) =ᵐ[volume.restrict S] K n := by
    change ∀ᵐ y ∂(volume : Measure (Config 2 n)).restrict S, (K n ∘ R.symm) y = K n y
    rw [ae_restrict_iff' hopen.measurableSet]
    filter_upwards [hae] with y hy hys using sub_eq_zero.mp (hy hys)
  have hpoint := eqOn_injective_config_of_ae_eq hcR hc heq
  have hRx : R x ∈ S := (rotationPointEquiv Q hQ).injective.comp hx
  simpa only [Function.comp_apply, R.symm_apply_apply] using (hpoint hRx).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
