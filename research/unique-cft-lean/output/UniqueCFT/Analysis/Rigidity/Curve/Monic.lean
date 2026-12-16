module

public import UniqueCFT.Analysis.Rigidity.RealPreparation.Prepare
public import UniqueCFT.Analysis.Rigidity.Approx.PolyRows

/-! Real preparation as a family of monic polynomials. The degree
and monicity hold at every parameter, even though analyticity of the
coefficient functions is only needed at the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial Approx.Universal
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure MonicFamily (p : E → ℝ[X]) : Prop where
  analytic : ∀ n, AnalyticAt ℝ (fun y => (p y).coeff n) 0
  degree : ∃ d : ℕ, ∀ y, (p y).natDegree = d
  monic : ∀ y, (p y).Monic
  central : p 0 = X ^ (p 0).natDegree

theorem MonicFamily.guard (L : E →L[ℝ] ℝ) :
    MonicFamily (fun y => X^2 - C ((L y)^2)) := by
  refine ⟨?_,⟨2,fun _ => natDegree_X_pow_sub_C _⟩,fun _ => monic_X_pow_sub_C _ (by decide),?_⟩
  · intro n
    by_cases h : n = 0
    · simp only [coeff_sub,h,coeff_C_zero]
      exact analyticAt_const.sub ((L.analyticAt 0).pow 2)
    simp only [coeff_sub,coeff_C,ite_eq_right h]
    exact analyticAt_const
  simp

theorem MonicFamily.from_coefficients {d : ℕ} {c : Fin d → E → ℝ}
    (hc : ∀ j, AnalyticAt ℝ (c j) 0) (hz : ∀ j, c j 0 = 0) :
    MonicFamily (fun x => principal fun j => c j x) := by
  refine ⟨?_,⟨d,fun _ => principal_degree _⟩,fun _ => principal_monic _,?_⟩
  · intro n
    by_cases h : n < d
    · simp only [principal_coeff _ h]
      exact hc _
    simp only [principal,coeff_add,row_coeff,dite_eq_right h]
    exact analyticAt_const
  simp only [principal,row,hz,map_zero,Finset.sum_const_zero,add_zero,natDegree_X_pow]

theorem monic_prepare [FiniteDimensional ℝ E] {f : E × ℝ → ℝ}
    (hf : AnalyticAt ℝ f (0,0)) (hne : ¬∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 0) :
    ∃ p : E → ℝ[X], MonicFamily p ∧ ∃ u : E × ℝ → ℝ,
      AnalyticAt ℝ u (0,0) ∧ u (0,0) ≠ 0 ∧ ∀ᶠ z in 𝓝 ((0:E),(0:ℝ)),
        f z = u z * (p z.1).eval z.2 := by
  obtain ⟨d,c,u,hc,hz,hu,hu₀,he⟩ := RealPreparation.prepare hf hne
  refine ⟨_,MonicFamily.from_coefficients hc hz,u,hu,hu₀,?_⟩
  filter_upwards [he] with z h
  simpa only [principal,row,eval_add,eval_pow,eval_X,eval_finsetSum,eval_monomial] using h

end UniqueCFT.Rigidity.Curve
end
