module

public import UniqueCFT.Entropy.Pulse.Short.Seam
public import UniqueCFT.Geometry.Pulse.AnchorPartition

/-! An open part of the flat wedge can be split at the sides of a
fixed box if its causal trace stays in that part. No duality of the
box or its complement is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Aperture

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set Sweep Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {w : ℝ} {z : ℂ} {V : Set Point} {σ : Slice}

def across (N : Net H) (V : Set Point) (w : ℝ) :=
  join (N.alg (V ∩ develop (Geometry.Pulse.Short.box w)))
    (N.alg (V ∩ Geometry.Pulse.Short.outside w))

private theorem off_sides (hw : 0 < w) (hz : 0 < z.im)
    (h₁ : z.re ≠ -w) (h₂ : z.re ≠ w) (h₃ : z.im ≠ w) :
    plane z ∈ develop (Geometry.Pulse.Short.box w) ∨
    plane z ∈ Geometry.Pulse.Short.outside w := by
  change z ∈ plane ⁻¹' develop (Geometry.Pulse.Short.box w) ∨
    z ∈ plane ⁻¹' develop (closure (Geometry.Pulse.Short.box w))ᶜ
  rw [plane_develop,plane_develop]
  apply or_iff_not_imp_right.mpr
  rw [mem_compl_iff,not_not,box_closed hw]
  intro h
  exact ⟨⟨lt_of_le_of_ne (abs_le.mp h.1).1 h₁.symm,lt_of_le_of_ne (abs_le.mp h.1).2 h₂⟩,
    hz,lt_of_le_of_ne h.2.2 h₃⟩

theorem across_plane (hh : HorizontalRemoval N) (hr : PlanarRigid Ω (planeNet N))
    (hw : 0 < w) (ho : IsOpen V) (hz : plane z ∈ V) (hp : 0 < z.im) :
    plane z ∈ N.localRegion (across N V w) := by
  let A := ball z 1 ∩ (above 0 ∩ plane ⁻¹' V)
  let B := A ∩ {y : ℂ | y.re ≠ -w}
  let C := B ∩ {y : ℂ | y.re ≠ w}
  have hA : IsOpen A := isOpen_ball.inter
    ((open_above _).inter (ho.preimage continuous_plane))
  have hb : Bornology.IsBounded A := isBounded_ball.subset inter_subset_left
  have hB : IsOpen B := hA.inter (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hC : IsOpen C := hB.inter (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hv : z ∈ A := ⟨mem_ball_self one_pos,hp,hz⟩
  refine ⟨_,isOpen_develop hA,
    (show z ∈ plane ⁻¹' develop A by rwa [plane_develop]),?_⟩
  rw [← planeNet_open _ hA]
  refine (hh.vertical hr hA hb (-w)).trans
    ((hh.vertical hr hB (hb.subset inter_subset_left) w).trans ?_)
  change planeNet N C ≤ _
  rw [planeNet_open _ hC]
  apply hh w _ _ hC
  intro y hy h₃
  have hy' : y ∈ A := hy.1.1
  rcases off_sides hw hy'.2.1 hy.1.2 hy.2 h₃ with ht | ht
  · exact ⟨_,ho.inter (isOpen_develop (open_rectangle _ _ _)),
      ⟨hy'.2.2,ht⟩,le_join_left _ _⟩
  · exact ⟨_,ho.inter (outside_open w),⟨hy'.2.2,ht⟩,le_join_right _ _⟩

theorem across_eq (hh : HorizontalRemoval N) (hr : PlanarRigid Ω (planeNet N))
    (hp : Propagates N) (hw : 0 < w) (ho : IsOpen V) (hv : V ⊆ region 0)
    (hb : plane '' frontier (Geometry.Pulse.Short.box w) ⊆ σ.graph)
    (hs : σ.StableOn V) : across N V w = N.alg V := by
  refine le_antisymm (join_le.mpr ⟨N.mono inter_subset_left,N.mono inter_subset_left⟩)
    ((hp σ _ _ ho (N.isOpen_localRegion _) ?_).trans (N.localRegion_le _))
  intro p h q hq hn
  have ht := hs p h q hq hn
  rcases Slice.split_rim (open_rectangle _ _ _) hb hq with hi | he | ⟨z,_,rfl⟩
  · exact ⟨_,ho.inter (isOpen_develop (open_rectangle _ _ _)),⟨ht,hi⟩,le_join_left _ _⟩
  · exact ⟨_,ho.inter (outside_open w),⟨ht,he⟩,le_join_right _ _⟩
  · exact across_plane hh hr hw ho ht (pos_of_mem (hv ht))

end UniqueCFT.Entropy.Pulse.Aperture
end
