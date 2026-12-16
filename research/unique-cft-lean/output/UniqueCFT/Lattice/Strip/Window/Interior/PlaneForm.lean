module

public import UniqueCFT.Lattice.Strip.Window.Interior.Reality
public import UniqueCFT.Entropy.Kosaki.ComplexVector
public import UniqueCFT.Entropy.Planar.Space

/-! The canonical real form of a plane record embedded in the complex
plane Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Entropy.Kosaki Entropy.Planar

variable {α : Type*} (m : MeasurableSpace α) [m₀ : MeasurableSpace α] (μ : Measure α)

abbrev RealSpace := ↥(lpMeas ℝ ℝ m 2 μ)

def inclusion : RealSpace m μ →L[ℝ] Space m μ :=
  ((Complex.ofRealCLM.compLpL 2 μ).comp (lpMeas ℝ ℝ m 2 μ).subtypeL).codRestrict
    ((lpMeas ℂ ℂ m 2 μ).restrictScalars ℝ) (fun x => complexVector_mem x.property)

def realProjection : Space m μ →L[ℝ] RealSpace m μ :=
  ((Complex.reCLM.compLpL 2 μ).comp
    ((lpMeas ℂ ℂ m 2 μ).subtypeL.restrictScalars ℝ)).codRestrict
      (lpMeas ℝ ℝ m 2 μ) (fun x => realPart_mem x.property)

theorem inclusion_ae (x : RealSpace m μ) :
    (inclusion m μ x).val =ᵐ[μ] fun ω => (x.val ω : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp x.val

theorem realProjection_ae (x : Space m μ) :
    (realProjection m μ x).val =ᵐ[μ] fun ω => (x.val ω).re :=
  Complex.reCLM.coeFn_compLp x.val

def planeForm : RealForm (RealSpace m μ) (Space m μ) where
  lift := inclusion m μ
  proj := realProjection m μ
  pairing x y := complexVector_inner x.val y.val
  retract x := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [realProjection_ae m μ (inclusion m μ x), inclusion_ae m μ x] with ω h₁ h₂
    exact h₁.trans ((congrArg Complex.re h₂).trans (Complex.ofReal_re _))
  orthogonal x := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [realProjection_ae m μ (Complex.I • inclusion m μ x), inclusion_ae m μ x,
      Lp.coeFn_smul Complex.I (inclusion m μ x).val, Lp.coeFn_zero ℝ 2 μ] with ω h₁ h₂ h₃ h₄
    refine h₁.trans ((congrArg Complex.re h₃).trans (Eq.trans ?_ h₄.symm))
    rw [Pi.smul_apply, smul_eq_mul, h₂, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rfl
  total z := by
    refine ⟨⟨realPart z.val, realPart_mem z.property⟩, ⟨imagPart z.val, imagPart_mem z.property⟩,
      Subtype.ext (complexVector_parts z.val).symm⟩

end UniqueCFT.StripWindow.Interior
end
