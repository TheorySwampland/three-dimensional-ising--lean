module

public import UniqueCFT.Lattice.Curve.GateSample
public import UniqueCFT.Lattice.Curve.RegionGroup
public import UniqueCFT.Entropy.SweepExterior
import UniqueCFT.Lattice.ContactTransfer.Margin
import Mathlib.Tactic.Linarith

/-! Seams may be ignored also for exterior readings. If one wing
contains the outside of a bounded region, comparison to a finite
subwindow follows from the finite-region exterior entropy inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Narrow

theorem Narrow.CurveCover.bounded {A : Set ℂ} (h : CurveCover A) :
    Bornology.IsBounded A := by
  obtain ⟨γ,u,v,hu,hγ,hi⟩ := h
  refine isBounded_iff_forall_norm_le.mpr
    ⟨(eVariationOn γ (Icc u v)).toReal + ‖γ u‖,fun z hz => ?_⟩
  obtain ⟨t,ht,rfl⟩ := hi hz
  have hdist := dist_triangle (γ t) (γ u) 0
  rw [dist_zero_right,dist_zero_right] at hdist
  exact hdist.trans (add_le_add (hγ.dist_le ht (left_mem_Icc.mpr hu)) le_rfl)

namespace Entropy.Sweep.Curve

open UniqueCFT.Geometry (planeReading placedEntropy planeReading_eq planeReading_pure conditional)

variable {A B U V X Y H : Set ℂ} {N : ℝ} {S : Finset Site → ℝ}

def OffSeam (A B : Set ℂ) : Prop := ∃ Γ : Set ℂ, CurveCover Γ ∧ ∀ z ∉ Γ, z ∈ A ↔ z ∈ B

namespace OffSeam

theorem refl (A : Set ℂ) : OffSeam A A := ⟨∅,CurveCover.empty,fun _ _ => Iff.rfl⟩

theorem symm (h : OffSeam A B) : OffSeam B A := by
  obtain ⟨Γ,hΓ,he⟩ := h
  exact ⟨Γ,hΓ,fun z hz => (he z hz).symm⟩

theorem union (h : OffSeam A B) (k : OffSeam U V) : OffSeam (A ∪ U) (B ∪ V) := by
  obtain ⟨Γ,hΓ,he⟩ := h
  obtain ⟨Δ,hΔ,hf⟩ := k
  exact ⟨Γ ∪ Δ,hΓ.union hΔ,fun z hz =>
    or_congr (he z (fun hh => hz (.inl hh))) (hf z (fun hh => hz (.inr hh)))⟩

theorem small (h : OffSeam A B) : CurveCover (A \ B) := by
  obtain ⟨Γ,hΓ,he⟩ := h
  exact hΓ.mono fun z hz => by_contra fun h => hz.2 ((he z h).mp hz.1)

theorem closure_le (h : OffSeam A B) (ha : IsOpen A) : closure A ⊆ closure B :=
  (closure_without_seam ha h.small).trans (closure_mono fun _ hx =>
    by_contra fun h => hx.2 ⟨hx.1,h⟩)

theorem closure_eq (h : OffSeam A B) (ha : IsOpen A) (hb : IsOpen B) :
    closure A = closure B :=
  Subset.antisymm (h.closure_le ha) (h.symm.closure_le hb)

theorem reading (h : OffSeam A B) (S : Finset Site → ℝ) (hN : 0 < N) :
    planeReading S (magnify N A) = planeReading S (magnify N B) := by
  obtain ⟨Γ,hΓ,he⟩ := h
  unfold planeReading placedEntropy
  apply integral_congr_ae
  filter_upwards [Gate.avoid_null hN hΓ.volume_zero] with ω hω
  congr 1
  ext i
  rw [mem_preimage,mem_preimage,ContactTransfer.mem_magnify_iff hN,
    ContactTransfer.mem_magnify_iff hN]
  exact he _ (hω i)

theorem conditional_eq (h : OffSeam A B) (k : OffSeam U V) (l : OffSeam X Y)
    (S : Finset Site → ℝ) (hN : 0 < N) :
    Curve.reading S N A U X = Curve.reading S N B V Y := by
  have hu (C D : Set ℂ) : magnify N C ∪ magnify N D = magnify N (C ∪ D) :=
    (image_union _ _ _).symm
  rw [Curve.reading,Curve.reading,conditional,conditional,hu,hu,hu,hu,hu,hu,
    (h.union k).reading S hN,(h.union l).reading S hN,h.reading S hN,
    ((h.union k).union l).reading S hN]

end OffSeam

private theorem compare_inside (he : ExteriorMonotone S)
    (hx : Window X) (hy : Window Y) (hv : Window V) (hh : Window Hᶜ)
    (dx : Disjoint X V) (dh : Disjoint H V) (hi : Y ⊆ H) :
    conditional (planeReading S) X Y V ≤ conditional (planeReading S) X H V := by
  let D := (X ∪ H ∪ V)ᶜ
  let K := X ∪ Y ∪ V
  have hd : Window D := by
    have h : D = Hᶜ \ (X ∪ V) := by ext; simp [D]; tauto
    rw [h]
    exact hh.sdiff (hx.union hv)
  have hk : Window K := (hx.union hy).union hv
  have heq : V ∪ D = (X ∪ H)ᶜ := by
    ext z
    constructor
    · rintro (hz|hz)
      · exact fun h => h.elim (fun hu => disjoint_left.mp dx hu hz)
          (fun hu => disjoint_left.mp dh hu hz)
      exact fun h => hz (.inl h)
    intro hz
    exact or_iff_not_imp_left.mpr fun hn h => h.elim hz hn
  have heq' : K \ V = X ∪ Y := by
    ext z
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,
      disjoint_left.mp (disjoint_union_left.mpr ⟨dx,dh.mono_left hi⟩) h⟩⟩
  have ht := mutualCost_le_exteriorCost he hv hd hv hk Subset.rfl subset_union_right
    (disjoint_left.mpr fun _ hz hm => hz (union_subset_union (union_subset_union
      Subset.rfl hi) Subset.rfl hm))
  rw [mutualCost,exteriorCost,heq'] at ht
  rw [conditional,conditional,← planeReading_pure S (X ∪ H),← planeReading_pure S (X ∪ H ∪ V),
    ← heq,planeReading_eq (hv.union hd),planeReading_eq hd,planeReading_eq (hx.union hy),
    planeReading_eq hk]
  linarith only [ht]

theorem reading_le_outer (he : ExteriorMonotone S) (hN : 0 < N)
    (hx : Window X) (hy : Window Y) (hv : Window V) (hh : Window Hᶜ)
    (dx : Disjoint X V) (dh : Disjoint H V) (hi : Y ⊆ H) :
    reading S N X Y V ≤ reading S N X H V := by
  have h : (magnify N H)ᶜ = magnify N Hᶜ := by
    ext
    simp only [mem_compl_iff,ContactTransfer.mem_magnify_iff hN]
  exact compare_inside he (hx.magnify hN) (hy.magnify hN) (hv.magnify hN)
    (h.symm ▸ hh.magnify hN) (scaled_disjoint hN dx) (scaled_disjoint hN dh)
    (image_mono hi)

end Entropy.Sweep.Curve
end UniqueCFT
end
