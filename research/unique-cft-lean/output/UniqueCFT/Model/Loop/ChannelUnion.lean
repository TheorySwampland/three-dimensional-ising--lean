module

public import UniqueCFT.Model.Loop.Channel
public import UniqueCFT.Model.Loop.Group

/-! The same deep opening is admissible at all four stages of a
two-wing reading. None of the exterior windows is shortened. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.ChannelExact

open Entropy.Sweep Metric Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {B U V X : Set ℂ} {q : ℝ}

theorem unions (h : ChannelExact M q X) (hw : Curve.Windows B U V)
    (hi : ball 0 q ⊆ B) (hx : closure (interior X) ⊆ B) (he : Curve.ExactUnions M B U V) :
    Curve.ExactUnions M (B \ closure (interior X)) U V := by
  have hu : Disjoint (closure (interior X)) U := hw.base_left.mono_left hx
  have hv : Disjoint (closure (interior X)) V := hw.base_right.mono_left hx
  have hj {E A : Set ℂ} (hd : Disjoint (closure (interior X)) E) :
      A \ closure (interior X) ∪ E = (A ∪ E) \ closure (interior X) := by
    apply Subset.antisymm
    · exact union_subset (sdiff_subset_sdiff_left subset_union_left)
        (fun _ hz => ⟨.inr hz,fun hh => disjoint_left.mp hd hh hz⟩)
    rintro z ⟨hz,hn⟩
    exact hz.elim (fun ha => .inl ⟨ha,hn⟩) Or.inr
  refine ⟨h B hw.base hw.base_bound hi he.base,?_,?_,?_⟩
  · rw [hj hu]
    exact h _ (hw.base.union hw.left) (hw.base_bound.union hw.left_bound)
      (hi.trans subset_union_left) he.left
  · rw [hj hv]
    exact h _ (hw.base.union hw.right) (hw.base_bound.union hw.right_bound)
      (hi.trans subset_union_left) he.right
  rw [hj hu,hj hv]
  exact h _ ((hw.base.union hw.left).union hw.right)
    ((hw.base_bound.union hw.left_bound).union hw.right_bound)
    (hi.trans (subset_union_left.trans subset_union_left)) he.full

end UniqueCFT.GNS.ChannelExact
end
