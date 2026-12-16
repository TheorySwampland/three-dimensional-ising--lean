module

public import UniqueCFT.Model.Loop.Admit
public import UniqueCFT.Lattice.Loop.ContactRegion

/-!
At an opening, the side sign excludes the opposite original window.
The only losses are curves of the removed material and, for a reverse
opening, the old corners that do not belong to the new open exterior.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Narrow Bornology

variable {p : LineCut} {A X Y : Set ℂ} {z : ℂ} (h : p.Valid)
include h

theorem Valid.open_wing (i : Bool) : IsBounded (p.gate.inner.wing i) := by
  apply isBounded_iff_forall_norm_le.mpr
  exact ⟨p.R,fun _ hz => h.support_le (show _ ∈ p.wing i from interior_subset hz).1⟩

theorem Valid.left_in (hz : z ∈ p.gate.inner.wing false) : z ∈ p.U ∪ (p.B \ p.hole) := by
  have ht : z ∈ p.wing false := interior_subset hz
  rcases ht.1 with (hz|hz)|hz
  · exact Or.inl hz
  · exact ((h.outlet _ hz).not_ge (show 0 ≤ p.x z from ht.2.2.le)).elim
  exact Or.inr hz

theorem Valid.right_in (hz : z ∈ p.gate.inner.wing true) : z ∈ p.V ∪ (p.B \ p.hole) := by
  have ht : z ∈ p.wing true := interior_subset hz
  rcases ht.1 with (hz|hz)|hz
  · have hs : 0 < -p.x z := ht.2.2
    exact ((h.inlet _ hz).not_ge (neg_pos.mp hs).le).elim
  · exact Or.inl hz
  exact Or.inr hz

theorem Valid.edge_cover (hr : p.gate.Regions) (ho : IsOpen A) (hx : IsOpen X)
    (hba : p.B ⊆ A) (hxy : Disjoint Y p.B) (hc : CurveCover (Y \ (A ∪ X))) :
    CurveCover ((Y ∪ (p.B \ p.hole)) \
      (p.gate.inner.openedBase (interior A) ∪ interior X)) := by
  apply (hc.union hr.hole).mono
  intro z hz
  have h₁ : z ∉ X := fun he => hz.2 (Or.inr (hx.interior_eq.symm ▸ he))
  have h₂ : z ∉ p.hole := by
    rcases hz.1 with he|he
    · exact fun hh => disjoint_left.mp hxy he (h.hole hh)
    exact he.2
  by_cases he : z ∈ A
  · right
    refine ⟨by_contra fun hn => hz.2 (Or.inl ⟨ho.interior_eq.symm ▸ he,?_⟩),
      fun hi => h₂ (interior_subset hi)⟩
    exact fun ht => hn (closure_mono interior_subset ht)
  left
  exact ⟨hz.1.resolve_right (fun hh => he (hba hh.1)),fun hx => hx.elim he h₁⟩

theorem Valid.inlet_cover (hr : p.gate.Regions) (ho : IsOpen A) (hx : IsOpen X)
    (hba : p.B ⊆ A) (hc : CurveCover (p.U \ (A ∪ X))) :
    CurveCover (p.gate.inner.wing false \
      (p.gate.inner.openedBase (interior A) ∪ interior X)) :=
  (h.edge_cover hr ho hx hba h.left hc).mono (sdiff_subset_sdiff_left fun _ => h.left_in)

theorem Valid.outlet_cover (hr : p.gate.Regions) (ho : IsOpen A) (hx : IsOpen X)
    (hba : p.B ⊆ A) (hc : CurveCover (p.V \ (A ∪ X))) :
    CurveCover (p.gate.inner.wing true \
      (p.gate.inner.openedBase (interior A) ∪ interior X)) :=
  (h.edge_cover hr ho hx hba h.right hc).mono (sdiff_subset_sdiff_left fun _ => h.right_in)

theorem Valid.inlet_direct (hr : p.gate.Regions) (ho : IsOpen p.B) (hx : IsOpen p.U) :
    CurveCover (p.gate.inner.wing false \
      (p.gate.inner.openedBase (interior p.B) ∪ interior p.U)) :=
  h.inlet_cover hr ho hx Subset.rfl (by rw [sdiff_eq_empty.mpr subset_union_right]; exact .empty)

theorem Valid.outlet_direct (hr : p.gate.Regions) (ho : IsOpen p.B) (hx : IsOpen p.V) :
    CurveCover (p.gate.inner.wing true \
      (p.gate.inner.openedBase (interior p.B) ∪ interior p.V)) :=
  h.outlet_cover hr ho hx Subset.rfl (by rw [sdiff_eq_empty.mpr subset_union_right]; exact .empty)

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
