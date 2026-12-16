module

public import UniqueCFT.Entropy.Mutual.ExteriorPost
public import UniqueCFT.Entropy.StateDominated

/-! Compatibility of a remote postselection with every nested local
restriction in a fixed finite volume. The two local entries may be
different, as may the two exterior spin patterns. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open Matrix MeasureTheory
open scoped ComplexOrder

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
    {s t u v b : Finset ι}

/-- Postselection on a region b, extended by zero to the local tests
that meet b. Those extensions disappear once b escapes to infinity. -/
def selected (v b : Finset ι) (T : Matrix (Pattern b) (Pattern b) ℂ) (s : Finset ι) :
    Matrix (Pattern s) (Pattern s) ℂ :=
  if hd : Disjoint s b then post (finiteJoint ν v hd) T else 0

theorem selected_eq (hd : Disjoint s b) (v : Finset ι) (T : Matrix (Pattern b) (Pattern b) ℂ) :
    selected ν v b T s = post (finiteJoint ν v hd) T := by
  simp [selected, hd]

theorem selected_order (hb : Disjoint s b) (hv : s ∪ b ⊆ v)
    {T : Matrix (Pattern b) (Pattern b) ℂ} (hT : Effect T) :
    (selected ν v b T s).PosSemidef ∧
      ((reduction ν s (v \ s)).map Complex.ofReal - selected ν v b T s).PosSemidef := by
  rw [selected_eq ν hb, ← traceRight_finiteJoint ν v hb hv]
  exact ⟨post_positive (finiteJoint_posSemidef ν v hb) hT.1,
    post_dominated (finiteJoint_posSemidef ν v hb) hT⟩

theorem joint_marginal (hd : Disjoint s t) (hu : s ∪ t = u)
    (hb : Disjoint u b) (hv : u ∪ b ⊆ v)
    (x y : Pattern s) (z w : Pattern b) :
    finiteJoint ν v (hb.mono_left (show s ⊆ u from hu ▸ Finset.subset_union_left)) (x,z) (y,w) =
      ∑ a : Pattern t, finiteJoint ν v hb ((split hd hu).symm (x,a),z)
        ((split hd hu).symm (y,a),w) := by
  have ht : t ⊆ u := hu ▸ Finset.subset_union_right
  have hd' : Disjoint (s ∪ b) t := Finset.disjoint_union_left.mpr ⟨hd,(hb.mono_left ht).symm⟩
  have hu' : s ∪ b ∪ t = u ∪ b := by rw [← hu, Finset.union_right_comm]
  simp only [finiteJoint, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [reduction_marginal ν hd' hu' hv]
  simp only [reduction_apply, cylinder_split_symm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Set.inter_right_comm _ (cylinder z) (cylinder a),
    Set.inter_right_comm _ (cylinder w) (cylinder a)]

theorem selected_marginal (hd : Disjoint s t) (hu : s ∪ t = u)
    (hb : Disjoint u b) (hv : u ∪ b ⊆ v) (T : Matrix (Pattern b) (Pattern b) ℂ)
    (x y : Pattern s) :
    selected ν v b T s x y = ∑ a : Pattern t,
      selected ν v b T u ((split hd hu).symm (x,a)) ((split hd hu).symm (y,a)) := by
  have hs : s ⊆ u := hu ▸ Finset.subset_union_left
  simp only [selected_eq ν (hb.mono_left hs), selected_eq ν hb, post_apply,
    joint_marginal ν hd hu hb hv, Complex.ofReal_sum, Finset.sum_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

end UniqueCFT.Entropy.Mutual.Remote
end
