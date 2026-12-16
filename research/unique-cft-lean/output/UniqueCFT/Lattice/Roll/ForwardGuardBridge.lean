module

public import UniqueCFT.Lattice.Roll.ForwardGuardWing
public import UniqueCFT.Lattice.Roll.ForwardWindow

/-! With the deep aperture already open, the same two terminal
contacts control the charge from the opposite annular side to a
single outer wing. The empty hole is essential in this second use. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Entropy.Sweep.Curve

variable {η ρ : ℝ} {i : Bool} {U V X Y : Set ℂ} {allowed : ℝ → Prop}
  (q : Twin η ρ U V)

def guardGate (q : Twin η ρ U V) : Gate :=
  {q.rail.gate with hole := ∅}

include q

theorem guard_windows (hu : IsOpen U) (hv : IsOpen V) (i : Bool) :
    Windows (guardBase η ρ i) (guardRest η ρ i) (outer U V i) := by
  have hb := guardBase_inside (η := η) (i := i) ⟨q.pos,q.small⟩
  have hr := guardRest_inside η ρ i
  have he : Bornology.IsBounded (outer U V i) := by
    cases i
    · exact (q.windows hu hv).left_bound
    exact (q.windows hu hv).right_bound
  exact ⟨guardBase_open _ _ _,guardRest_open _ _ _,outer_open hu hv i,
    isBounded_ball.subset hb,isBounded_ball.subset hr,he,guard_disjoint _ _ _,
    (q.outer_disk i).symm.mono_left hb,(q.outer_disk i).symm.mono_left hr⟩

theorem guard_cuts : q.guardGate.Cuts ∅ := by
  have h := q.valid.cuts
  exact ⟨h.disjoint,h.central,h.exterior,h.guards,h.cut_inside,h.keep_inside,
    h.guard_free,h.cut_free,h.far_free,h.prior_free,h.central_free,h.pieces,h.ends,h.groups⟩

theorem guard_opening (hw : Windows (guardBase η ρ i) X Y)
    (hx : X ⊆ q.rail.wing false) (hy : Y ⊆ q.rail.wing true) :
    q.guardGate.Opens ∅ (guardBase η ρ i) X Y := by
  refine ⟨disjoint_bot_left,hw.base_left.symm,hw.base_right.symm,empty_subset _,
    Or.inl (fun _ h => False.elim h),hx.trans subset_union_left,hy.trans subset_union_left,?_,?_⟩
  · intro z hz
    have he : z ∈ q.rail.joint := hz
    exact Or.inl ⟨Or.inl (q.joint_eq ▸ he),fun h => h⟩
  intro z hz
  rcases q.guard_raw i hz.1 with h|h
  · cases i
    · exact Or.inl (Or.inl (Or.inl h))
    exact Or.inl (Or.inl (Or.inr h))
  exact Or.inl (Or.inr h)

theorem guard_decompose (ha : allowed ρ)
    (ho : q.guardGate.Opens ∅ (guardBase η ρ i) X Y) :
    Bridge allowed (q.guardGate.price 1) ∅ (guardBase η ρ i) X Y :=
  .split q.guardGate q.guard_cuts ho q.seam_cover (fun k _ => terminal q.pos ha η (ray k))

theorem guard_bridge (hu : IsOpen U) (hv : IsOpen V) (ha : allowed ρ) (i : Bool) :
    Bridge allowed (q.guardGate.price 1) ∅ (guardBase η ρ i) (guardRest η ρ i) (outer U V i) := by
  have hw := q.guard_windows hu hv i
  cases i
  · exact (q.guard_decompose ha (q.guard_opening hw.symm
      (q.outer_raw false) (q.rest_raw false))).swap
  exact q.guard_decompose ha (q.guard_opening hw (q.rest_raw true) (q.outer_raw true))

end UniqueCFT.Geometry.Roll.Twin
end
