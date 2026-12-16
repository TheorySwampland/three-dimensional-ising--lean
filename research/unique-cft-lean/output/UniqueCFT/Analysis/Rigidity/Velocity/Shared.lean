module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallAffine
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineShape
import Mathlib.Tactic.Module

/-! The common translation set for a proposed scalar slope on a
ball. Every translation is admissible at the anchor, and within the
given absolute error of an admissible velocity at all sample points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric Filter
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shared (F : E → ℝ) (C k a : ℝ) (S : Set E) (x : E) : Set E :=
  {b | k • x + b ∈ body F C x ∧
    ∀ y ∈ S, ∃ v ∈ body F C y, ‖v-(k • y+b)‖ ≤ a}

variable {F : E → ℝ} {C k a ε : ℝ} {S : Set E} {x y : E}

theorem shared_convex (F : E → ℝ) (C k a : ℝ) (S : Set E) (x : E) :
    Convex ℝ (shared F C k a S x) := by
  rintro u ⟨hu,hU⟩ v ⟨hv,hV⟩ r s hr hs he
  have ht (z : E) : k • z+(r • u+s • v) = r • (k • z+u)+s • (k • z+v) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]
  refine ⟨?_,fun y hy => ?_⟩
  · rw [ht]
    exact body_convex _ _ _ hu hv hr hs he
  obtain ⟨w,hw,h₁⟩ := hU y hy
  obtain ⟨p,hp,h₂⟩ := hV y hy
  refine ⟨_,body_convex _ _ _ hw hp hr hs he,?_⟩
  rw [ht,show r • w+s • p-(r • (k • y+u)+s • (k • y+v)) =
    r • (w-(k • y+u))+s • (p-(k • y+v)) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg hr,norm_smul_of_nonneg hs]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hr) (mul_le_mul_of_nonneg_left h₂ hs)).trans_eq
    (by rw [← add_mul,he,one_mul])

variable [FiniteDimensional ℝ E]

private theorem translated_compact (F : E → ℝ) (C k a : ℝ) (y : E) :
    IsCompact {b | ∃ v ∈ body F C y, ‖v-(k • y+b)‖ ≤ a} := by
  let g : E × E → E := fun z => z.1-z.2-k • y
  have hg : Continuous g := (continuous_fst.sub continuous_snd).sub continuous_const
  have he : {b | ∃ v ∈ body F C y, ‖v-(k • y+b)‖ ≤ a} =
      g '' (body F C y ×ˢ closedBall (0:E) a) := by
    ext b
    constructor
    · rintro ⟨v,hv,h⟩
      exact ⟨(v,v-(k • y+b)),⟨hv,mem_closedBall_zero_iff.mpr h⟩,by dsimp [g]; module⟩
    rintro ⟨⟨v,u⟩,⟨hv,hu⟩,rfl⟩
    refine ⟨v,hv,?_⟩
    rw [show v-(k • y+g (v,u)) = u by dsimp [g]; module]
    exact mem_closedBall_zero_iff.mp hu
  rw [he]
  exact ((body_compact _ _ _).prod (isCompact_closedBall _ _)).image hg

theorem shared_compact (F : E → ℝ) (C k a : ℝ) (S : Set E) (x : E) :
    IsCompact (shared F C k a S x) := by
  have h : IsCompact {b | k • x + b ∈ body F C x} := by
    have he : {b | k • x + b ∈ body F C x} = (fun v => v-k • x) '' body F C x := by
      ext b
      constructor
      · exact fun hb => ⟨_,hb,add_sub_cancel_left _ _⟩
      rintro ⟨v,hv,rfl⟩
      simpa only [mem_ofPred_eq,add_sub_cancel] using hv
    rw [he]
    exact (body_compact _ _ _).image (continuous_id'.sub continuous_const)
  have he : shared F C k a S x = {b | k • x + b ∈ body F C x} ∩
      ⋂ y ∈ S, {b | ∃ v ∈ body F C y, ‖v-(k • y+b)‖ ≤ a} := by
    ext b
    simp only [shared,mem_inter_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact h.inter_right (isClosed_biInter fun y _ => (translated_compact F C k a y).isClosed)

theorem shared_exists (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < z.2 →
      ∃ k ∈ Icc (1:ℝ) C, (shared F C k (ε*z.2) (closedBall z.1 z.2) z.1).Nonempty := by
  obtain ⟨C,hC,h⟩ := Ball.affine hF hz hn hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z he hr
  obtain ⟨u,hu,k,hk,hg⟩ := he hr
  refine ⟨k,hk,u-k • z.1,?_,fun y hy => ?_⟩
  · rwa [add_sub_cancel]
  obtain ⟨v,hv,_,hv'⟩ := (hg y hy).1
  refine ⟨v,hv,?_⟩
  rwa [show v-(k • y+(u-k • z.1)) = (v-u)-k • (y-z.1) by module]

end UniqueCFT.Rigidity.Velocity
end
