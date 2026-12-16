module

public import UniqueCFT.Entropy.Pulse.Variation.FixedBorder
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform room between the moving edge and the stationary border.
The compact set of edge points includes all allowed downward values
of the active profile on the closed marked interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set Metric

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p q r : Path} {f g : Shape}
    {A : RailPiece R} {z : Point} {i : Bool} {a b t x c : ℝ}

def clear (A : RailPiece R) (i : Bool) : Set Point :=
  {z | (A.left z.2.2).2.1 < z.2.1 ∧ z.2.1 < (A.right z.2.2).2.1 ∧
    ∀ y ∈ fixedBorder A i, spacelike z y}

theorem clear_open (ha : A.Regular) (i : Bool) : IsOpen (clear A i) := by
  simp only [clear,ofPred_and]
  have hl := ha.left_cont
  have hr := ha.right_cont
  refine IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop)) (IsOpen.inter
    (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_spacelike_family
      (fixedBorder_compact ha i) continuous_id))

theorem clear_fixed (R h τ k : ℝ) (p : Path) (e : f (!i) = g (!i)) :
    clear (middlePiece R h τ k p f) i = clear (middlePiece R h τ k p g) i := by
  have hs : (middlePiece R h τ k p f).side (!i) = (middlePiece R h τ k p g).side (!i) := by
    funext y
    simp only [RailPiece.side,middlePiece,e]
  unfold clear fixedBorder
  rw [hs]
  rfl

theorem edge_clear (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q)
    (hx : x ∈ Ioo 0 (offset R h τ k p i)) (hc : c ≤ j.val i x) :
    edgePoint R i x c ∈ clear (middlePiece R h τ k p j.val) i := by
  let A := middlePiece R h τ k p j.val
  have ha : A.Regular := middle_regular _ _ _ _ (j.property.elim (·.lip) (·.lip))
  have hl : (A.left (orient i R)).2.1 < x := by
    cases i <;> simpa only [A,middlePiece,rim,orient_false,orient_true,width_neg,width_radius,
      neg_zero] using hx.1
  have hr : x < (A.right (orient i R)).2.1 := by
    cases i <;> simpa [A,middlePiece,transport,move,rim,offset,mul_comm] using hx.2
  refine ⟨hl,hr,fun y hy => ?_⟩
  have hm : A.side i x ∈ A.border := by
    refine .inr (mem_iUnion.mpr ⟨i,mem_image_of_mem _ ?_⟩)
    rw [show A.span i = _ from middle_span R h τ k p j.val i]
    exact Ioo_subset_Icc_self hx
  exact edgePoint_separate hc (fixedBorder_height ha s.radius hy)
    (index_separate he hw j hm (fixedBorder_subset i A hy) (fixedBorder_ne ha s.radius hl hr hy))

theorem compact_trace (i : Bool) (hf : Continuous (f i)) (a b t : ℝ) :
    IsCompact {v : ℝ × ℝ | v.1 ∈ Icc a b ∧ t ≤ v.2 ∧ v.2 ≤ f i v.1} := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := t) (b := M))).of_isClosed_subset ?_ ?_
  · simp only [ofPred_and]
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (hf.comp continuous_fst)))
  intro y hy
  exact ⟨hy.1,hy.2.1,hy.2.2.trans ((le_abs_self _).trans (hM _ hy.1))⟩

theorem uniform_clear (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) (i : Bool) (t : ℝ)
    (hI : Icc a b ⊆ Ioo 0 (offset R h τ k p i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x c : ℝ, x ∈ Icc a b → t ≤ c → c ≤ j.val i x →
      ball (edgePoint R i x c) d ⊆ clear (middlePiece R h τ k p j.val) i := by
  have hj : ∀ u, Geometry.Pulse.Layer.Lip (j.val u) := j.property.elim (·.lip) (·.lip)
  have hs := (compact_trace (f := j.val) i (hj i).continuous a b t).image
    (show Continuous (fun v : ℝ × ℝ => edgePoint R i v.1 v.2) by unfold edgePoint; fun_prop)
  have ha := middle_regular (R := R) h τ k p hj
  obtain ⟨d,hd,hu⟩ := hs.exists_thickening_subset_open (clear_open ha i) (by
    rintro _ ⟨y,hy,rfl⟩
    exact edge_clear he hw j (hI hy.1) hy.2.2)
  refine ⟨d,hd,fun x c hx ht hc y hy => hu (mem_thickening_iff.mpr ?_)⟩
  exact ⟨edgePoint R i x c,⟨(x,c),⟨hx,ht,hc⟩,rfl⟩,hy⟩

end UniqueCFT.Entropy.Pulse.Variation
end
