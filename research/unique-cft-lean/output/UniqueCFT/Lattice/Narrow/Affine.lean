module

public import UniqueCFT.Lattice.Narrow.Family
import Mathlib.Tactic.Linarith

/-! A bounded subset of a proper affine line in the complex plane
is covered by one compact smooth path. The parallel disjoint case
corresponds to a nonzero constant equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.CurveCover

open Set Bornology

theorem affine {A : Set ℂ} (hA : IsBounded A) {x y c : ℝ}
    (hne : ¬ ∀ z : ℂ, x*z.re + y*z.im + c = 0)
    (h : ∀ z ∈ A, x*z.re + y*z.im + c = 0) : CurveCover A := by
  obtain ⟨R, hr⟩ := hA.exists_norm_le
  let M := max R 0
  have hm : -M ≤ M := neg_le_self (le_max_right _ _)
  by_cases hy : y = 0
  · by_cases hx : x = 0
    · have hs : A = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun z hz => hne fun _ => ?_
        simpa only [hx, hy, zero_mul, add_zero, zero_add] using h z hz
      rw [hs]
      exact empty
    let γ : ℝ → ℂ := fun t => ((-c / x : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hc : ContDiffOn ℝ 1 γ (Icc (-M) M) :=
      contDiffOn_const.add (Complex.ofRealCLM.contDiff.contDiffOn.mul contDiffOn_const)
    apply (smooth hm hc).mono
    intro z hz
    have h₁ : |z.im| ≤ M := (Complex.abs_im_le_norm z).trans ((hr z hz).trans (le_max_left _ _))
    refine ⟨z.im, abs_le.mp h₁, ?_⟩
    have he : -c/x = z.re := (div_eq_iff hx).mpr (by have hh := h z hz; rw [hy] at hh; linarith only [hh])
    simpa only [γ, he] using Complex.re_add_im z
  let γ : ℝ → ℂ := fun t => (t : ℂ) + (((-x*t-c)/y : ℝ) : ℂ) * Complex.I
  have hc : ContDiffOn ℝ 1 γ (Icc (-M) M) := by
    have hs : ContDiffOn ℝ 1 (fun t : ℝ => (-x*t-c)/y) (Icc (-M) M) := by fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffOn.add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hs).mul contDiffOn_const)
  apply (smooth hm hc).mono
  intro z hz
  have h₁ : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans ((hr z hz).trans (le_max_left _ _))
  refine ⟨z.re, abs_le.mp h₁, ?_⟩
  have he : (-x*z.re-c)/y = z.im := (div_eq_iff hy).mpr (by linarith only [h z hz])
  simpa only [γ, he] using Complex.re_add_im z

end UniqueCFT.Narrow.CurveCover
end
