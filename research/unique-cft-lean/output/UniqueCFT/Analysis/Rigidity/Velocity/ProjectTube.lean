module

public import UniqueCFT.Analysis.Rigidity.Velocity.SharedProjection
import Mathlib.Tactic.Module

/-! Each sampled inequality is thickened by the absolute error of the
local affine approximation. The translated tubes then contain a whole
common affine graph, so any permutation of the projections fixes it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C k a : ℝ} {S : Set E} {x y z b : E}

def tube (F : E → ℝ) (C a : ℝ) (y : E) : Set E :=
  {u | ∃ v ∈ body F C y, ‖v-u‖ ≤ a}

theorem tube_compact [FiniteDimensional ℝ E] (F : E → ℝ) (C a : ℝ) (y : E) : IsCompact (tube F C a y) := by
  have he : tube F C a y = (fun v : E × E => v.1-v.2) ''
      (body F C y ×ˢ closedBall (0:E) a) := by
    ext u
    constructor
    · rintro ⟨v,hv,he⟩
      exact ⟨(v,v-u),⟨hv,mem_closedBall_zero_iff.mpr he⟩,sub_sub_cancel _ _⟩
    rintro ⟨⟨v,w⟩,⟨hv,hw⟩,rfl⟩
    refine ⟨v,hv,?_⟩
    rw [sub_sub_cancel]
    exact mem_closedBall_zero_iff.mp hw
  rw [he]
  exact ((body_compact _ _ _).prod (isCompact_closedBall _ _)).image
    (continuous_fst.sub continuous_snd)

theorem tube_convex (F : E → ℝ) (C a : ℝ) (y : E) : Convex ℝ (tube F C a y) := by
  rintro u ⟨v,hv,he⟩ w ⟨z,hz,hf⟩ r s hr hs hh
  refine ⟨_,body_convex _ _ _ hv hz hr hs hh,?_⟩
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg hr,norm_smul_of_nonneg hs]
  exact (add_le_add (mul_le_mul_of_nonneg_left he hr)
    (mul_le_mul_of_nonneg_left hf hs)).trans_eq (by rw [← add_mul,hh,one_mul])

def tubeBody [FiniteDimensional ℝ E] (h : (tube F C a y).Nonempty) : Body E :=
  ⟨_,h,(tube_compact _ _ _ _).isComplete,tube_convex _ _ _ _⟩

theorem tube_shared (hb : b ∈ shared F C k a S x) (hy : y ∈ S) (z : E) :
    k • z+b-k • (z-y) ∈ tube F C a y := by
  rw [show k • z+b-k • (z-y) = k • y+b by module]
  exact hb.2 _ hy

theorem tube_exists (h : (shared F C k a S x).Nonempty) (hy : y ∈ S) :
    (tube F C a y).Nonempty := by
  obtain ⟨b,hb⟩ := h
  exact ⟨_,tube_shared hb hy x⟩

end UniqueCFT.Rigidity.Velocity
end
