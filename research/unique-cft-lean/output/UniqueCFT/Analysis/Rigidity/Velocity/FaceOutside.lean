module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceHull
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Positivity

/-! Separation of all the directions away from the lineality space
by a vector perpendicular to it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S T : Set E} {ε : ℝ}

theorem separator (hk : IsCompact T) (ht : T ⊆ S) (hn : ∀ g ∈ T, g ∉ normal S) :
    ∃ w ∈ (normal S)ᗮ, ‖w‖ ≤ 1 ∧ ∀ g ∈ T, 0 < ⟪g,w⟫ := by
  let N := normal S
  obtain ⟨f,r,s,hf,hrs,hg⟩ := geometric_hahn_banach_closed_compact (N.convex)
    (N.isClosed_of_finiteDimensional) (convex_convexHull ℝ T) (hull_compact hk) (outside ht hn)
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have he (x : E) : ⟪x,v⟫ = f x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hp : v ∈ Nᗮ := by
    intro x hx
    rw [he]
    by_contra h
    have hl := hf _ (N.smul_mem (r/f x) hx)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h] at hl
    exact lt_irrefl _ hl
  let a := ‖v‖+1
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a⁻¹ • v,Nᗮ.smul_mem _ hp,?_,fun g hg' => ?_⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_le_iff₀ ha,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hr := hf _ N.zero_mem
  rw [map_zero] at hr
  rw [real_inner_smul_right,he]
  exact mul_pos (inv_pos.mpr ha) ((hr.trans hrs).trans (hg _ (subset_convexHull ℝ _ hg')))

theorem transverse (hk : IsCompact S) (hε : 0 < ε) :
    ∃ w ∈ (normal S)ᗮ, ‖w‖ ≤ 1 ∧
      ∀ g ∈ S, ‖g-(normal S).starProjection g‖ < ε ∨ 0 < ⟪g,w⟫ := by
  let T := S ∩ {g | ε ≤ ‖g-(normal S).starProjection g‖}
  have ht : IsCompact T := hk.inter_right (isClosed_le continuous_const
    ((continuous_id'.sub (normal S).starProjection.continuous).norm))
  have hn : ∀ g ∈ T, g ∉ normal S := by
    intro g hg hm
    have hd : ε ≤ ‖g-(normal S).starProjection g‖ := hg.2
    rw [Submodule.starProjection_eq_self_iff.mpr hm,sub_self,norm_zero] at hd
    exact hε.not_ge hd
  obtain ⟨w,hw,he,hg⟩ := separator ht inter_subset_left hn
  exact ⟨w,hw,he,fun g hs => or_iff_not_imp_left.mpr fun h => hg _ ⟨hs,le_of_not_gt h⟩⟩

end UniqueCFT.Rigidity.Velocity.Face
end
