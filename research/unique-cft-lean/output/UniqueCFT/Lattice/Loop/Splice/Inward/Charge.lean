module

public import UniqueCFT.Entropy.Splice.Inward.Place
public import UniqueCFT.Lattice.Curve.Split
public import UniqueCFT.Entropy.Pulse.Platform

/-! Return the fixed gap to the two sides only after transfer to the
physical field. This comparison uses the two possible orders of a
conditional increment. It needs no duality at the added strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward

open Anchor Metric Set Curve PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {B C U V X : Set ℂ}
    {r b s d L : ℝ}

private theorem interval (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (h : Windows B U V) (k : Windows C X V)
    (hi : C ⊆ B) (he : B ∪ U ⊆ C ∪ X) :
    charge Ω M B U V ≤ charge Ω M C X V := by
  have ht := hm.isotone he
  rw [join_union hm hc h.base h.left h.base_bound h.left_bound,
    join_union hm hc k.base k.left k.base_bound k.left_bound] at ht
  exact chargeAt_le_of_interval hΩ (hm.isotone hi) ht (hm.locality h.base_right)
    ((hm.locality k.base_right).join_left (hm.locality k.gap))

theorem charge_bound (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (hg : PlanarRigid Ω M) (hr : 0 < r) (b s d L : ℝ) :
    charge Ω M (ground r b s d L) (right r b s d) (left r b s d L) ≤
      charge Ω M (ball 0 r) (backward r b L) (forward r b) := by
  have hw := original hr b L
  have hp := placed hr b s d L
  let E := trail r b L ∩ apron s d
  have hk : Windows (disk r ∪ E) (stream r b) (left r b s d L) :=
    hw.follow (hw.right.inter (apron_open _ _)) inter_subset_left hp.right sdiff_subset
      (disjoint_left.mpr fun _ he hv => hv.2 (subset_closure he.2))
  have hi : disk r ∪ E ⊆ ground r b s d L :=
    union_subset_union Subset.rfl (inter_subset_inter subset_union_right Subset.rfl)
  have he : ground r b s d L ∪ right r b s d ⊆ disk r ∪ E ∪ stream r b := by
    rintro z ((hh|hh)|hh)
    · exact Or.inl (Or.inl hh)
    · exact hh.1.elim Or.inr (fun hv => Or.inl (Or.inr ⟨hv,hh.2⟩))
    exact Or.inr hh.1
  have hu : disk r ∪ E ∪ left r b s d L ⊆ disk r ∪ trail r b L :=
    union_subset (union_subset_union Subset.rfl inter_subset_left)
      (sdiff_subset.trans subset_union_right)
  refine (interval hΩ hm hc hp hk hi he).trans ?_
  rw [charge_symm hΩ hm hk]
  refine (interval hΩ hm hc hk.symm hw.symm subset_union_left hu).trans_eq ?_
  have hx := charge_frame hΩ hg 1 (pole r) (windows hr b L)
  have h₁ : Curve.frame 1 (pole r) = (fun z => z-pole r) := by
    funext z
    simp [Curve.frame]
  have h₂ : (fun z => z-pole r) ⁻¹' ball 0 r = ball (pole r) r := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,sub_zero]
  rw [h₁,h₂] at hx
  exact hx

end UniqueCFT.Entropy.Sweep.Splice.Inward
end
