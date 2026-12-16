module

public import UniqueCFT.Lattice.Curve.Openness
public import UniqueCFT.Lattice.Curve.Seam
import UniqueCFT.Lattice.ContactTransfer.Margin

/-! Reversing the full quantum condition on the same lattice. The
condition can be the unbounded side of the partition. Only the two
tested wings and the omitted interfaces have finite extent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Narrow Set Bornology MeasureTheory
open UniqueCFT.Geometry (planeReading planeReading_eq planeReading_pure)

variable {A B U V : Set ℂ} {N : ℝ}

theorem cover_union (ha : CurveCover (frontier A)) (hb : CurveCover (frontier B)) :
    CurveCover (frontier (A ∪ B)) :=
  (ha.union hb).mono ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem GeneralWindows.reverse (h : GeneralWindows B U V) :
    GeneralWindows (closure (B ∪ U ∪ V))ᶜ U V := by
  have hi : Disjoint (closure (B ∪ U ∪ V))ᶜ (B ∪ U ∪ V) :=
    disjoint_left.mpr fun _ hx hy => hx (subset_closure hy)
  refine ⟨isClosed_closure.isOpen_compl,h.left,h.right,?_,h.left_bound,h.right_bound,
    hi.mono_right (subset_union_right.trans subset_union_left),hi.mono_right subset_union_right,
    h.gap,?_,h.left_curve,h.right_curve⟩
  · rcases h.base_bound with hb|hb
    · right
      rw [compl_compl]
      exact ((hb.union h.left_bound).union h.right_bound).closure
    left
    exact hb.subset (compl_subset_compl.mpr (subset_union_left.trans
      (subset_union_left.trans subset_closure)))
  rw [frontier_compl]
  exact (cover_union (cover_union h.base_curve h.left_curve) h.right_curve).mono
    frontier_closure_subset

theorem plane_scaled_pure (S : Finset Site → ℝ) (hN : 0 < N) (A : Set ℂ) :
    planeReading S (magnify N Aᶜ) = planeReading S (magnify N A) := by
  have he : magnify N Aᶜ = (magnify N A)ᶜ := by
    ext
    simp only [ContactTransfer.mem_magnify_iff hN,mem_compl_iff]
  rw [he,planeReading_pure]

theorem plane_scaled_congr (S : Finset Site → ℝ) (hN : 0 < N)
    (ha : Window A) (hb : Window B) (he : A =ᵐ[volume] B) :
    planeReading S (magnify N A) = planeReading S (magnify N B) := by
  rw [planeReading_eq (ha.magnify hN),planeReading_eq (hb.magnify hN)]
  exact integral_congr_ae ((scaled_sites hN ha hb he).mono fun _ hh => congrArg S hh)

theorem plane_reverse (S : Finset Site → ℝ) (hN : 0 < N)
    (ha : IsOpen A) (hx : IsBounded A ∨ IsBounded Aᶜ)
    (hb : IsOpen B) (hy : IsBounded B) (hd : Disjoint A B)
    (hf : CurveCover (frontier (A ∪ B))) :
    planeReading S (magnify N A) =
      planeReading S (magnify N ((closure (A ∪ B))ᶜ ∪ B)) := by
  let T := (closure (A ∪ B))ᶜ ∪ B
  have ht : IsOpen T := isClosed_closure.isOpen_compl.union hb
  have hi : T ⊆ Aᶜ := by
    rintro x (hz|hz)
    · exact fun h => hz (subset_closure (.inl h))
    exact disjoint_left.mp hd.symm hz
  have hs : CurveCover (Aᶜ \ T) := by
    apply hf.mono
    intro x hz
    exact ⟨by_contra fun h => hz.2 (.inl h),
      fun h => (interior_subset h).elim hz.1 (fun h => hz.2 (.inr h))⟩
  rcases hx with hu|hu
  · have hi' : A ⊆ Tᶜ := fun _ ha ht => hi ht ha
    have hb' : IsBounded Tᶜ := (hu.union hy).closure.subset
      (fun _ hx => by_contra fun h => hx (.inl h))
    have hs' : CurveCover (Tᶜ \ A) := hs.mono fun _ hz => ⟨hz.2,hz.1⟩
    rw [← plane_scaled_pure S hN T]
    exact plane_scaled_congr S hN ⟨ha.measurableSet,hu⟩
      ⟨ht.measurableSet.compl,hb'⟩ (ae_of_cover hi' hs')
  rw [← plane_scaled_pure S hN A]
  exact plane_scaled_congr S hN ⟨ha.measurableSet.compl,hu⟩
    ⟨ht.measurableSet,hu.subset hi⟩ (ae_of_cover hi hs).symm

theorem GeneralWindows.reading_reverse (h : GeneralWindows B U V) (S : Finset Site → ℝ)
    (hN : 0 < N) :
    reading S N B U V = reading S N (closure (B ∪ U ∪ V))ᶜ U V := by
  have ha := cover_union (cover_union h.base_curve h.left_curve) h.right_curve
  have hb (X : Set ℂ) (hx : IsBounded X) : IsBounded (B ∪ X) ∨ IsBounded (B ∪ X)ᶜ :=
    h.base_bound.imp (fun h => h.union hx)
      (fun h => h.subset (compl_subset_compl.mpr subset_union_left))
  have hl := plane_reverse S hN (h.base.union h.left) (hb U h.left_bound) h.right h.right_bound
    (disjoint_union_left.mpr ⟨h.base_right,h.gap⟩) ha
  have hr := plane_reverse S hN (h.base.union h.right) (hb V h.right_bound) h.left h.left_bound
    (disjoint_union_left.mpr ⟨h.base_left,h.gap.symm⟩) (by rwa [union_right_comm])
  rw [union_right_comm B V U] at hr
  have ht := plane_reverse S hN h.base h.base_bound (h.left.union h.right)
    (h.left_bound.union h.right_bound)
    (disjoint_union_right.mpr ⟨h.base_left,h.base_right⟩) (by rwa [← union_assoc])
  rw [← union_assoc,← union_assoc] at ht
  have hf := plane_reverse S hN ((h.base.union h.left).union h.right)
    (by rw [union_assoc]; exact hb _ (h.left_bound.union h.right_bound))
    isOpen_empty isBounded_empty (disjoint_empty _) (by rwa [union_empty])
  simp only [union_empty] at hf
  have he (X Y : Set ℂ) : magnify N X ∪ magnify N Y = magnify N (X ∪ Y) :=
    (image_union _ _ _).symm
  simp only [reading,Geometry.conditional,he,hl,hr,ht,hf]
  ring

end UniqueCFT.Entropy.Sweep.Curve
end
