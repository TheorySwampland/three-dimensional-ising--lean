module

public import UniqueCFT.Lattice.Loop.Splice.Tail
public import UniqueCFT.Entropy.Splice.Exchange

/-! For two contacts of the same orientation the second comparison
keeps the first wing in the condition. The only tail error is the
exterior information of the fixed observation and the opposite plate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Filter Anchor QFTModel.Ising3D

variable {A B D V T : Set ℂ} {N : ℕ → ℝ} {ε : ℝ}

private theorem same_chain (S : Finset Site → ℝ) (n : ℝ) (A B V W : Set ℂ) :
    Curve.reading S n B A (V ∪ W) =
    Curve.reading S n B A V + Curve.reading S n (B ∪ V) A W := by
  rw [Curve.reading_symm,Curve.reading_chain,Curve.reading_symm S n B V A,
    Curve.reading_symm S n (B ∪ V) W A]

private theorem same_cover (hi : A ∪ B ∪ D ∪ V ⊆ T)
    (hab : Disjoint A B) (had : Disjoint A D) (hav : Disjoint A V) (hbd : Disjoint B D)
    (hdv : Disjoint D V) :
    let W := T \ (A ∪ B ∪ D ∪ V)
    T \ (D ∪ ∅) = B ∪ A ∪ (V ∪ W) ∧ T \ (D ∪ A ∪ ∅) = B ∪ (V ∪ W) := by
  have ha : A ⊆ T := (subset_union_left.trans (subset_union_left.trans subset_union_left)).trans hi
  have hb : B ⊆ T := (subset_union_right.trans (subset_union_left.trans subset_union_left)).trans hi
  have hv : V ⊆ T := subset_union_right.trans hi
  simp only [union_empty]
  constructor <;> ext z <;> simp only [Set.mem_sdiff,mem_union] <;> grind

theorem same_side (ν : CriticalState) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < N n)
    (ha : Window A) (hb : Window B) (hd : Window D) (hv : Window V)
    (hab : Disjoint A B) (had : Disjoint A D) (hav : Disjoint A V)
    (hbd : Disjoint B D) (_hbv : Disjoint B V) (hdv : Disjoint D V) (he : 0 < ε) :
    ∃ L : ℝ, A ∪ B ∪ D ∪ V ⊆ ball 0 L ∧ ∀ᶠ n in atTop,
      exchange (planeEntropy ν) (magnify (N n) A) (magnify (N n) B) (magnify (N n) D) <
        Curve.reading (planeEntropy ν) (N n) B A V +
          Curve.reading (planeEntropy ν) (N n) (B ∪ V) A
            (ball 0 L \ (A ∪ B ∪ D ∪ V)) + ε := by
  have hw := ((ha.union hb).union hd).union hv
  obtain ⟨L,hL,ht⟩ := tail_average ν hN hp (hd.union ha) hw he
  have hi := subset_union_right.trans hL
  have hj : D ∪ ∅ ⊆ ball (0:ℂ) L := by
    rw [union_empty]
    exact subset_union_left.trans (subset_closure.trans (subset_union_left.trans hL))
  obtain ⟨hu,hk⟩ := same_cover hi hab had hav hbd hdv
  refine ⟨L,hi,?_⟩
  filter_upwards [ht] with n hn
  have hh := truncated (S := planeEntropy ν) (regionEntropy_exteriorMonotone (planeLaw ν))
    (planeEntropy_empty ν) (hp n) ha hd hb window_empty
    (hv.union ((window_ball 0 L).sdiff hw)) (window_ball 0 L) hj hu hk
  have h₀ : Curve.reading (planeEntropy ν) (N n) D A ∅ = 0 := by
    simp only [Curve.reading,Geometry.conditional,magnify,image_empty,union_empty,
      add_sub_cancel_right,sub_self]
  rw [h₀,zero_add,union_empty,same_chain,exchange,add_comm] at hh
  exact hh.trans_lt (add_lt_add_of_le_of_lt le_rfl hn)

end UniqueCFT.Entropy.Sweep.Splice
end
