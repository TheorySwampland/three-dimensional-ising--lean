module

public import UniqueCFT.Entropy.Kosaki.GermSigma

/-! Real and imaginary parts of local L² vectors. Complexification
commutes with conditioning and with pullback by a symmetry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open MeasureTheory Submodule
open scoped ComplexConjugate

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

abbrev complexVector (u : Lp ℝ 2 μ) := Complex.ofRealCLM.compLp u
abbrev realPart (u : Lp ℂ 2 μ) := Complex.reCLM.compLp u
abbrev imagPart (u : Lp ℂ 2 μ) := Complex.imCLM.compLp u

theorem complexVector_inner (u v : Lp ℝ 2 μ) :
    inner ℂ (complexVector u) (complexVector v) = (inner ℝ u v : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp u, Complex.ofRealCLM.coeFn_compLp v]
    with ω h₁ h₂
  rw [Real.inner_apply]
  simp only [complexVector, h₁, h₂, RCLike.inner_apply, Complex.ofRealCLM_apply,
    Complex.conj_ofReal, Complex.ofReal_mul]
  exact mul_comm _ _

theorem complexVector_parts (u : Lp ℂ 2 μ) :
    complexVector (realPart u) + Complex.I • complexVector (imagPart u) = u := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp u, Complex.imCLM.coeFn_compLp u,
    Complex.ofRealCLM.coeFn_compLp (realPart u), Complex.ofRealCLM.coeFn_compLp (imagPart u),
    Lp.coeFn_smul Complex.I (complexVector (imagPart u)),
    Lp.coeFn_add (complexVector (realPart u)) (Complex.I • complexVector (imagPart u))]
    with ω hr hi h₁ h₂ h₃ h₄
  rw [h₄, Pi.add_apply, h₃, Pi.smul_apply, smul_eq_mul]
  unfold complexVector
  rw [h₁, h₂]
  unfold realPart imagPart
  rw [hr, hi, mul_comm]
  exact Complex.re_add_im _

theorem complexVector_mem {u : Lp ℝ 2 μ} (hu : u ∈ lpMeas ℝ ℝ m 2 μ) :
    complexVector u ∈ lpMeas ℂ ℂ m 2 μ :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
    (mem_lpMeas_iff_aestronglyMeasurable.mp hu)).congr (Complex.ofRealCLM.coeFn_compLp' u).symm)

theorem realPart_mem {u : Lp ℂ 2 μ} (hu : u ∈ lpMeas ℂ ℂ m 2 μ) :
    realPart u ∈ lpMeas ℝ ℝ m 2 μ :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr ((Complex.reCLM.continuous.comp_aestronglyMeasurable
    (mem_lpMeas_iff_aestronglyMeasurable.mp hu)).congr (Complex.reCLM.coeFn_compLp' u).symm)

theorem imagPart_mem {u : Lp ℂ 2 μ} (hu : u ∈ lpMeas ℂ ℂ m 2 μ) :
    imagPart u ∈ lpMeas ℝ ℝ m 2 μ :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr ((Complex.imCLM.continuous.comp_aestronglyMeasurable
    (mem_lpMeas_iff_aestronglyMeasurable.mp hu)).congr (Complex.imCLM.coeFn_compLp' u).symm)

theorem complexVector_comp {R : Ω → Ω} (hR : MeasurePreserving R μ μ) (u : Lp ℝ 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℂ R hR (complexVector u) =
      complexVector (Lp.compMeasurePreservingₗᵢ ℝ R hR u) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hR).trans
    ((hR.quasiMeasurePreserving.ae_eq_comp (Complex.ofRealCLM.coeFn_compLp' u)).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (Complex.ofRealCLM.coeFn_compLp' _).symm
  filter_upwards [Lp.coeFn_compMeasurePreserving u hR] with ω hω
  exact congrArg Complex.ofRealCLM hω.symm

theorem complexVector_project
    [(lpMeas ℝ ℝ m 2 μ).HasOrthogonalProjection] [(lpMeas ℂ ℂ m 2 μ).HasOrthogonalProjection]
    (u : Lp ℝ 2 μ) :
    (lpMeas ℂ ℂ m 2 μ).starProjection (complexVector u) =
      complexVector ((lpMeas ℝ ℝ m 2 μ).starProjection u) := by
  refine eq_starProjection_of_mem_of_inner_eq_zero (complexVector_mem
    ((lpMeas ℝ ℝ m 2 μ).starProjection_apply_mem _)) ?_
  have ht (v : Lp ℝ 2 μ) (hv : v ∈ lpMeas ℝ ℝ m 2 μ) :
      inner ℂ (complexVector u - complexVector ((lpMeas ℝ ℝ m 2 μ).starProjection u))
        (complexVector v) = 0 := by
    rw [inner_sub_left, complexVector_inner, complexVector_inner, ← Complex.ofReal_sub,
      ← inner_sub_left, starProjection_inner_eq_zero u _ hv, Complex.ofReal_zero]
  intro v hv
  rw [← complexVector_parts v, inner_add_right, inner_smul_right,
    ht _ (realPart_mem hv), ht _ (imagPart_mem hv), mul_zero, zero_add]

end UniqueCFT.Entropy.Kosaki
end
