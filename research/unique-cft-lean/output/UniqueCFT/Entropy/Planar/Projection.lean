module

public import UniqueCFT.Entropy.Planar.Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! The projection onto a subrecord inside the common plane space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter
open scoped InnerProductSpace

variable {α : Type*} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)]

omit [Fact (m ≤ m₀)] in
theorem eq_of_ae {x y : Space m μ} (h : x.val =ᵐ[μ] y.val) : x = y :=
  Subtype.ext (Lp.ext h)

omit [Fact (m ≤ m₀)] in
theorem operator_ext {S T : Space m μ →L[ℂ] Space m μ}
    (h : ∀ x, (S x).val =ᵐ[μ] (T x).val) : S = T :=
  ContinuousLinearMap.ext (fun x => eq_of_ae (h x))

variable (μ) (hn : n ≤ m)

/-- Conditional expectation inside the plane Hilbert space. -/
def projection : Space m μ →L[ℂ] Space m μ :=
  let P := condExpL2 ℂ ℂ (μ := μ) (hn.trans (Fact.out : m ≤ m₀))
  let Q := (lpMeas ℂ ℂ n 2 μ).subtypeL.comp (P.comp (lpMeas ℂ ℂ m 2 μ).subtypeL)
  Q.codRestrict (lpMeas ℂ ℂ m 2 μ) (fun x =>
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((lpMeas.aestronglyMeasurable (P x.val)).mono hn))

theorem projection_adapted (x : Space m μ) :
    AEStronglyMeasurable[n] (projection μ hn x).val μ :=
  lpMeas.aestronglyMeasurable
    (condExpL2 ℂ ℂ (hn.trans (Fact.out : m ≤ m₀)) x.val)

theorem projection_star : star (projection μ hn) = projection μ hn := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  exact inner_condExpL2_left_eq_right (𝕜 := ℂ) (hm := hn.trans (Fact.out : m ≤ m₀))
    (f := x.val) (g := y.val)

variable [IsFiniteMeasure μ]

theorem projection_ae (x : Space m μ) :
    (projection μ hn x).val =ᵐ[μ] μ[x.val|n] := by
  have h := (Lp.memLp x.val).condExpL2_ae_eq_condExp (𝕜 := ℂ)
    (hn.trans (Fact.out : m ≤ m₀))
  rw [Lp.toLp_coeFn] at h
  exact h

theorem projection_fixed_iff (x : Space m μ) :
    projection μ hn x = x ↔ AEStronglyMeasurable[n] x.val μ := by
  constructor
  · intro h
    nth_rw 1 [← h]
    exact projection_adapted μ hn x
  · intro h
    exact eq_of_ae ((projection_ae μ hn x).trans (condExp_of_aestronglyMeasurable'
      (hn.trans (Fact.out : m ≤ m₀)) h ((Lp.memLp x.val).integrable (by norm_num))))

theorem projection_idem : projection μ hn * projection μ hn = projection μ hn :=
  ContinuousLinearMap.ext fun x => (projection_fixed_iff μ hn _).mpr
    (projection_adapted μ hn x)

end UniqueCFT.Entropy.Planar
end
