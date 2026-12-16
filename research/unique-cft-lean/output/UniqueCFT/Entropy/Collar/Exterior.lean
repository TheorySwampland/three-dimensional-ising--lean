module

public import UniqueCFT.Entropy.Collar.Flip

/-! The planar action is stated only for bounded open sets away
from its pole. For the original disk remove the pole on one circle.
For the exterior, exhaust by bounded windows before removing the
outer circular seam. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy Entropy.Sweep Entropy.PulseWord.Algebra Wedge Metric Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {u : Motion H} {s r t η c : ℝ}

theorem flipped_disk (hm : PlanarLocal M) (hc : CircleCover M 1)
    (hr : 0 < r) (h : c ∈ Ioo (0:ℝ) 1)
    (hu : ∀ E : Set ℂ, IsOpen E → Bornology.IsBounded E →
      (∀ z ∈ closure E, z-c*r ≠ 0) → conjugate u (M E) = M (flip r c '' E)) :
    Apart (conjugate u (M (ball 0 r))) (M (ball 0 1)) := by
  rw [Apart,conjugate_le]
  apply hc _ isOpen_ball isBounded_ball ((c:ℂ)*r+1)
  rintro z ⟨hz,he⟩
  have hd : z ≠ (c:ℂ)*r := by
    intro heq
    apply he
    simp [heq]
  have hs := (isOpen_ball.inter (isOpen_ne_fun continuous_id continuous_const)).mem_nhds
    (show z ∈ ball (0:ℂ) r ∩ {v : ℂ | v ≠ (c:ℂ)*r} from ⟨hz,hd⟩)
  obtain ⟨d,hp,hb⟩ := nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨d,hp,fun _ hy => (hb (ball_subset_closedBall hy)).1,?_⟩
  rw [← conjugate_le,hu _ isOpen_ball isBounded_ball
    (fun _ hy => sub_ne_zero.mpr (hb (closure_ball_subset_closedBall hy)).2)]
  apply hm.locality
  apply disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩
  have ht := hb (ball_subset_closedBall hy)
  exact flip_out hr h (sub_ne_zero.mpr ht.2) (by simpa [mem_ball] using ht.1)

theorem exterior_cover (hm : Monotone M) (hl : Isolated.OpenLimit M)
    (hc : CircleCover M r) {T : VonNeumannAlgebra H} {U V : Set ℂ}
    (ho : IsOpen U) (hv : IsOpen V) {B : Set ℂ}
    (hs : ∀ z : ℂ, ‖z‖ < r → z ∉ closure B → z ∈ U ∪ V)
    (hu : M U ≤ T) (hw : M V ≤ T)
    (he : ∀ z : ℂ, ∀ d : ℝ, 0 < d → closedBall z d ⊆ (closedBall 0 r)ᶜ →
      M (ball z d) ≤ T) :
    M (closure B)ᶜ ≤ T := by
  let X (n : ℕ) := (closure B)ᶜ ∩ ball (0 : ℂ) n
  have hx (n : ℕ) : IsOpen (X n) := isClosed_closure.isOpen_compl.inter isOpen_ball
  have hy : Monotone X := fun _ _ h => inter_subset_inter_right _
    (ball_subset_ball (Nat.cast_le.mpr h))
  have hz : ⋃ n, X n = (closure B)ᶜ := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
    exact mem_iUnion.mpr ⟨n,hz,hn⟩
  rw [← hz]
  apply hl X hy hx
  intro n
  apply hc _ (hx n) (isBounded_ball.subset inter_subset_right) 0
  rintro z ⟨hz,hd⟩
  rw [mem_sphere,dist_zero_right] at hd
  rcases lt_or_gt_of_ne hd with hr|hr
  · rcases hs z hr hz.1 with hzu|hzv
    · obtain ⟨e,he',hs'⟩ := Metric.isOpen_iff.mp ((hx n).inter ho) z ⟨hz,hzu⟩
      exact ⟨e,he',hs'.trans inter_subset_left,(hm (hs'.trans inter_subset_right)).trans hu⟩
    obtain ⟨e,he',hs'⟩ := Metric.isOpen_iff.mp ((hx n).inter hv) z ⟨hz,hzv⟩
    exact ⟨e,he',hs'.trans inter_subset_left,(hm (hs'.trans inter_subset_right)).trans hw⟩
  have hi : z ∈ (closedBall (0:ℂ) r)ᶜ := by simpa [mem_closedBall] using hr
  obtain ⟨d,hp,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (((hx n).inter isClosed_closedBall.isOpen_compl).mem_nhds ⟨hz,hi⟩)
  exact ⟨d,hp,ball_subset_closedBall.trans (hb.trans inter_subset_left),
    he z d hp (hb.trans inter_subset_right)⟩

end UniqueCFT.Geometry.Collar.Band
end
