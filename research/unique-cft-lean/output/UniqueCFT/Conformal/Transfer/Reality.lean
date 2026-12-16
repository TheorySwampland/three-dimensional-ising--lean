module

public import UniqueCFT.Lattice.Strip.Window.Interior.Proxy

/-! Realification of Euclidean representatives preserves every complex
pairing with a record subspace, as that subspace is closed under real
and imaginary parts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Entropy.Kosaki
open scoped ComplexConjugate RealInnerProductSpace

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {w b : Lp ℂ 2 μ}

theorem realPart_norm (w : Lp ℂ 2 μ) : ‖complexVector (realPart w)‖ ≤ ‖w‖ := by
  rw [complex_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Complex.reCLM.coeFn_compLp w] with ω h
  change ‖Complex.reCLM.compLp w ω‖ ≤ _
  rw [h,Complex.reCLM_apply,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem imagPart_norm (w : Lp ℂ 2 μ) : ‖complexVector (imagPart w)‖ ≤ ‖w‖ := by
  rw [complex_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Complex.imCLM.coeFn_compLp w] with ω h
  change ‖Complex.imCLM.compLp w ω‖ ≤ _
  rw [h,Complex.imCLM_apply,Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

theorem realPart_inner (w : Lp ℂ 2 μ) (x : Lp ℝ 2 μ) :
    (inner ℂ w (complexVector x)).re = ⟪realPart w,x⟫ := by
  conv_lhs => rw [← complexVector_parts w]
  simp [inner_add_left, inner_smul_left, complexVector_inner]

theorem imagPart_inner (w : Lp ℂ 2 μ) (x : Lp ℝ 2 μ) :
    (inner ℂ w (complexVector x)).im = -⟪imagPart w,x⟫ := by
  conv_lhs => rw [← complexVector_parts w]
  simp [inner_add_left, inner_smul_left, complexVector_inner]

theorem realPart_pair (h : ∀ x ∈ lpMeas ℂ ℂ m 2 μ, inner ℂ w x = inner ℂ b x) :
    ∀ x ∈ lpMeas ℂ ℂ m 2 μ, inner ℂ (complexVector (realPart w)) x =
      inner ℂ (complexVector (realPart b)) x := by
  intro x hx
  apply complex_pair _ hx
  intro y hy
  rw [← realPart_inner, ← realPart_inner, h _ (complexVector_mem hy)]

theorem imagPart_pair (h : ∀ x ∈ lpMeas ℂ ℂ m 2 μ, inner ℂ w x = inner ℂ b x) :
    ∀ x ∈ lpMeas ℂ ℂ m 2 μ, inner ℂ (complexVector (imagPart w)) x =
      inner ℂ (complexVector (imagPart b)) x := by
  intro x hx
  apply complex_pair _ hx
  intro y hy
  apply neg_injective
  rw [← imagPart_inner, ← imagPart_inner, h _ (complexVector_mem hy)]

end UniqueCFT.StripWindow.Interior
end
