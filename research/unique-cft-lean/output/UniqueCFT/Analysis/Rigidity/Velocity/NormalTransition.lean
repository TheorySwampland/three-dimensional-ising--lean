module

public import UniqueCFT.Analysis.Rigidity.Velocity.NormalAffine
public import UniqueCFT.Analysis.Rigidity.Velocity.NormalBound
public import UniqueCFT.Analysis.Rigidity.Velocity.SharedProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! On overlapping cells, balance controls the displacement needed
to replace the normal part of one affine approximation by another.
The radius in the estimate is that of the overlap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Slope

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {F : E → ℝ}
    {C k l a d δ r : ℝ} {S T U : Set E} {x y z b c v : E}

theorem Balanced.near (hb : Balanced F S δ N)
    (he : ∀ u ∈ S, ∃ w ∈ body F C u, ‖w-v‖ ≤ a) :
    δ * ‖N.starProjection v‖ ≤ a := by
  obtain ⟨u,hu,hp,hf⟩ := hb v
  obtain ⟨w,hw,hd⟩ := he u hu
  have hm := ((fderiv ℝ F u).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd hp.le)
  rw [map_sub,Real.norm_eq_abs] at hm
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [hw.2.2,hf,(abs_le.mp hm).2]

theorem Balanced.cell (hb : Balanced F S δ N) (hs : S ⊆ T)
    (hr : S ⊆ closedBall x r) (hu : b ∈ shared F C k a T y) :
    δ * ‖N.starProjection (k • x+b)‖ ≤ a+ |k| * r := by
  apply hb.near (C := C)
  intro u hu'
  obtain ⟨w,hw,he⟩ := hu.2 u (hs hu')
  refine ⟨w,hw,(norm_sub_le_norm_sub_add_norm_sub w (k • u+b) _).trans
    (add_le_add he ?_)⟩
  rw [add_sub_add_right_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hr hu')) (abs_nonneg _)

theorem Balanced.transition (hb : Balanced F S δ N) (hd : 0 ≤ δ)
    (hr : S ⊆ closedBall x r) (ht : S ⊆ T) (hu : S ⊆ U)
    (hb₁ : b ∈ shared F C k a T y) (hb₂ : c ∈ shared F C l d U z) :
    δ * ‖replace N (k • x+b) (l • x+c) - (k • x+b)‖ ≤
      a+d+(|k|+|l|)*r := by
  rw [replace,add_sub_cancel_left,map_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd).trans ?_
  linarith only [hb.cell ht hr hb₁,hb.cell hu hr hb₂]

theorem shared_normal (k : ℝ) (b : E)
    (hc : c ∈ shared F C l d T z) (hy : y ∈ T) (hg : gradient F y ∈ N) :
    0 ≤ fderiv ℝ F y (replace N (k • y+b) (l • y+c)) + ‖fderiv ℝ F y‖*d := by
  obtain ⟨v,hv,he⟩ := hc.2 y hy
  rw [replace_derivative _ _ _ hg]
  obtain ⟨_,_,h⟩ := body_error hv he
  exact h

end UniqueCFT.Rigidity.Velocity.Slope
end
