module

public import UniqueCFT.Analysis.Rigidity.Velocity.NormalAffine
public import UniqueCFT.Analysis.Rigidity.Velocity.BallAffine
import Mathlib.Tactic.Linarith

/-! Transfer the scalar approximation on a ball to a matrix
compatible with the preceding affine map. The extra error is paid
only by the component of the gradient outside the normal space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter Metric
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε C k l : ℝ}
    {N M : Submodule ℝ E} {A : E →L[ℝ] E}

theorem Slope.replace_test (h : Slope C k M A) (hN : N ≤ M) (u v : E)
    (x y : E) {d : ℝ}
    (he : F y ≤ fderiv ℝ F y (v+l • (y-x)) + d) :
    F y ≤ fderiv ℝ F y (replace N u v + update A N k l (y-x)) + d +
      ‖gradient F y - N.starProjection (gradient F y)‖ *
        ‖(v+l • (y-x))-(u+A (y-x))‖ := by
  have hb := replace_gap N (u+A (y-x)) (v+l • (y-x)) (gradient F y)
  rw [h.replace_affine hN,inner_gradient_left,inner_gradient_left] at hb
  linarith only [he,(abs_le.mp hb).2]

theorem Slope.replace_exact (h : Slope C k M A) (hN : N ≤ M) (u v : E)
    (x y : E) {d : ℝ}
    (he : F y ≤ fderiv ℝ F y (v+l • (y-x)) + d) (hn : gradient F y ∈ N) :
    F y ≤ fderiv ℝ F y (replace N u v + update A N k l (y-x)) + d := by
  rw [← h.replace_affine hN,replace_derivative _ _ _ hn]
  exact he

theorem Ball.normal (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < z.2 →
      ∃ v ∈ body F C z.1, ∃ l ∈ Icc (1:ℝ) C,
      ∀ {M N : Submodule ℝ E} {k : ℝ} {A : E →L[ℝ] E}, Slope C k M A → N ≤ M →
        ∀ u : E, ∃ B : E →L[ℝ] E, ∃ b : E,
          Slope C l N B ∧ ‖b-u‖ ≤ ‖v-u‖ ∧ Nᗮ.starProjection b = Nᗮ.starProjection u ∧
          (∀ t ∈ Nᗮ, B t = A t) ∧
          ∀ y ∈ closedBall z.1 z.2, gradient F y ∈ N →
            F y ≤ fderiv ℝ F y (b+B (y-z.1)) + ‖fderiv ℝ F y‖ * (ε*z.2) := by
  obtain ⟨C,hC,h⟩ := affine hF hz hn hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z h' hr
  obtain ⟨v,hv,l,hl,hq⟩ := h' hr
  refine ⟨v,hv,l,hl,?_⟩
  intro M N k A hA hN u
  exact ⟨_,_,hA.updated hN hl,Slope.replace_distance N u v,Slope.replace_tangent N u v,
    Slope.tangent A N k l,fun y hy => hA.replace_exact hN u v _ _ (hq y hy).2⟩

end UniqueCFT.Rigidity.Velocity
end
