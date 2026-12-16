module

public import UniqueCFT.Analysis.Rigidity.Velocity.Ball
public import UniqueCFT.Analysis.Rigidity.Velocity.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! An affine approximation on an entire ball, with an exact lower
bound for the derivative of the observable at each supporting
velocity. The additive error is measured in units of the ball radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter Metric
open scoped Topology RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε r : ℝ} {x y : E}

theorem Fitted.halfspace {b : E × ℝ} (h : Fitted F C ε r x y b) :
    F y ≤ fderiv ℝ F y (-b.1 + b.2 • (y-x)) + ‖fderiv ℝ F y‖ * (ε*r) := by
  obtain ⟨w,hw,_,he⟩ := h
  let L := fderiv ℝ F y
  have ht := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [show w-b.1+b.2 • (y-x) = w+(-b.1+b.2 • (y-x)) by abel,map_add,Real.norm_eq_abs] at ht
  have hd : L w ≤ - F y := hw.2.2
  change F y ≤ L _ + ‖L‖ * _
  linarith only [hd,(abs_le.mp ht).1]

variable [FiniteDimensional ℝ E]

theorem affine (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < z.2 →
      ∃ u ∈ body F C z.1, ∃ k ∈ Icc (1:ℝ) C,
      ∀ y ∈ closedBall z.1 z.2,
        (∃ v ∈ body F C y, link C z.1 y u v ∧ ‖(v-u)-k • (y-z.1)‖ ≤ ε*z.2) ∧
        F y ≤ fderiv ℝ F y (u + k • (y-z.1)) + ‖fderiv ℝ F y‖ * (ε*z.2) := by
  have hs := simultaneous (sign_select (Cloud E (Count E) × ℝ))
  obtain ⟨C,hC,h⟩ := supported hs hF hz hn hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z h' hr
  obtain ⟨b,hb,hg⟩ := h' hr
  exact ⟨-b.1,hb.1.positive hn,b.2,hb.2,fun y hy =>
    ⟨(hg y hy).positive hn,(hg y hy).halfspace⟩⟩

end UniqueCFT.Rigidity.Velocity.Ball
end
