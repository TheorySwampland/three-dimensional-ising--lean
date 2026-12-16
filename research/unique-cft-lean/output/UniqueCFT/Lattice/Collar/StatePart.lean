module

public import UniqueCFT.Lattice.Collar.State

/-! Off the two transverse levels, taking interiors and then closing
the omitted strip does not change the accepted transverse coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Entropy.Sweep.Curve

variable {p : LineCut} {a b : ℝ} {i : Bool} {z : ℂ}

theorem area_wing (H : p.Bend a b) (c : LineCut.Portion)
    (hz : z ∈ c.area (p.flex H).gate.inner i) : z ∈ interior (p.wing i) := by
  have hw : (p.flex H).gate.inner.wing i = interior (p.wing i) := by
    change interior ((p.flex H).wing i) = _
    rw [LineCut.flex_wing]
  have hk : (p.flex H).gate.inner.keep i ⊆ interior (p.wing i) := by
    change interior ((p.flex H).keep i) ⊆ _
    rw [LineCut.flex_keep]
    exact interior_mono fun _ h => h.1
  have hc : (p.flex H).gate.inner.cut i ⊆ interior (p.wing i) := by
    change interior ((p.flex H).cut i) ⊆ _
    rw [LineCut.flex_cut]
    exact interior_mono fun _ h => h.1
  cases c
  · exact hz.elim
  · exact hk hz.1
  · exact hw ▸ hz.1
  · exact hw ▸ hz.1
  · exact hw ▸ hz
  exact hz.elim (fun h => hw ▸ h.1) (fun h => hc h)

theorem accepts_iff (H : p.Bend a b) (c : LineCut.Portion) (hc : Continuous (p.coord i))
    (hz : z ∈ interior (p.wing i)) (ha : p.coord i z ≠ a) (hb : p.coord i z ≠ b) :
    z ∈ c.area (p.flex H).gate.inner i ↔ accepts c a b (p.coord i z) := by
  have hw : z ∈ (p.flex H).gate.inner.wing i := by
    change z ∈ interior ((p.flex H).wing i)
    rwa [LineCut.flex_wing]
  have hk : z ∈ (p.flex H).gate.inner.keep i ↔ p.coord i z < b := by
    change z ∈ interior ((p.flex H).keep i) ↔ _
    rw [LineCut.flex_keep]
    refine ⟨fun h => ((interior_subset h).2).lt_of_ne hb,fun h => ?_⟩
    refine interior_maximal ?_ ((isOpen_interior (s := p.wing i)).inter
      (isOpen_lt hc (continuous_const (y := b)))) ⟨hz,h⟩
    exact fun _ e => ⟨interior_subset e.1,e.2.le⟩
  have hs : z ∈ (p.flex H).gate.inner.cut i ↔ a < p.coord i z ∧ p.coord i z < b := by
    change z ∈ interior ((p.flex H).cut i) ↔ _
    rw [LineCut.flex_cut]
    refine ⟨fun h => ⟨(interior_subset h).2.1.lt_of_ne ha.symm,
      (interior_subset h).2.2.lt_of_ne hb⟩,fun h => ?_⟩
    refine interior_maximal ?_ ((isOpen_interior (s := p.wing i)).inter
      ((isOpen_lt (continuous_const (y := a)) hc).inter (isOpen_lt hc (continuous_const (y := b)))))
      ⟨hz,h⟩
    exact fun _ e => ⟨interior_subset e.1,e.2.1.le,e.2.2.le⟩
  have hk' : z ∈ closure ((p.flex H).gate.inner.keep i) ↔ p.coord i z < b := by
    refine ⟨fun h => ?_,fun h => subset_closure (hk.mpr h)⟩
    change z ∈ closure (interior ((p.flex H).keep i)) at h
    rw [LineCut.flex_keep] at h
    have he : p.coord i z ≤ b := by
      refine closure_minimal ?_ (isClosed_le hc (continuous_const (y := b))) h
      exact fun _ e => (interior_subset e).2
    exact he.lt_of_ne hb
  have hs' : z ∈ closure ((p.flex H).gate.inner.cut i) ↔ a < p.coord i z ∧ p.coord i z < b := by
    refine ⟨fun h => ?_,fun h => subset_closure (hs.mpr h)⟩
    change z ∈ closure (interior ((p.flex H).cut i)) at h
    rw [LineCut.flex_cut] at h
    have he : a ≤ p.coord i z ∧ p.coord i z ≤ b := by
      refine closure_minimal ?_ ((isClosed_le (continuous_const (y := a)) hc).inter
        (isClosed_le hc (continuous_const (y := b)))) h
      exact fun _ e => (interior_subset e).2
    exact ⟨he.1.lt_of_ne ha.symm,he.2.lt_of_ne hb⟩
  cases c <;> simp only [LineCut.Portion.area,accepts,mem_union,mem_sdiff,
    hw,hk,hs,hk',hs',true_and]
  all_goals
    rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with h'|h' <;>
      first | solve | linarith only [h,h',H.lt] | simp [h,h',h.not_gt,h'.not_gt]

end UniqueCFT.Geometry.Collar.Band
end
