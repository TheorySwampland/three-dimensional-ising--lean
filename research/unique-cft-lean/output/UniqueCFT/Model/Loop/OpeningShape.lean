module

public import UniqueCFT.Lattice.Curve.OuterReading
public import UniqueCFT.Lattice.Curve.Openness
public import UniqueCFT.Lattice.Curve.Reverse
public import UniqueCFT.Model.Loop.Admit
import UniqueCFT.Lattice.Planar.SeamLimit

/-! Geometry of the two splits at an open gate. Removing the closed
original wings first leaves the desired open condition up to a controlled
seam. The unused portions of both original wings have zero area. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Narrow Bornology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {B U V W : Set ℂ} {g : Gate}

theorem OffSeam.of_diff (hu : CurveCover (U \ V)) (hv : CurveCover (V \ U)) :
    OffSeam U V :=
  ⟨_,hu.union hv,fun _ hz => ⟨fun h => by_contra fun e => hz (.inl ⟨h,e⟩),
    fun h => by_contra fun e => hz (.inr ⟨h,e⟩)⟩⟩

theorem OffSeam.bounded (h : OffSeam U V) (hv : IsBounded V) : IsBounded U :=
  (hv.union h.small.bounded).subset fun _ hz => or_iff_not_imp_left.mpr fun hn => ⟨hz,hn⟩

theorem OffSeam.trans (h : OffSeam U V) (k : OffSeam V W) : OffSeam U W := by
  obtain ⟨Γ,hΓ,he⟩ := h
  obtain ⟨Δ,hΔ,hf⟩ := k
  exact ⟨Γ ∪ Δ,hΓ.union hΔ,fun z hz =>
    (he z (fun hh => hz (.inl hh))).trans (hf z (fun hh => hz (.inr hh)))⟩

namespace Gate

def sideBase (g : Gate) (U : Set ℂ) (i : Bool) := g.wing i \ closure U

def remainderWing (g : Gate) (U : Set ℂ) (i : Bool) := g.wing i \ closure (g.sideBase U i)

def parts (g : Gate) (U V : Set ℂ) :=
  g.joint ∪ g.sideBase U false ∪ g.sideBase V true

theorem Opens.base_seam (h : g.Opens ∅ B U V) (hr : g.Regions) :
    OffSeam (g.openedBase B ∪ g.hole) B := by
  refine ⟨frontier g.hole,hr.hole,fun z hz => ⟨fun hu => hu.elim (fun hx => hx.1) (fun hx => h.hole hx),?_⟩⟩
  intro hb
  exact or_iff_not_imp_right.mpr fun hn =>
    ⟨hb,fun hc => hz ⟨hc,fun hi => hn (interior_subset hi)⟩⟩

theorem remainder_seam (hs : CurveCover g.seam)
    (hu : IsOpen U) (hc : CurveCover (frontier U)) {i : Bool}
    (hi : U ⊆ g.wing i ∪ g.seam) : OffSeam (g.remainderWing U i) U := by
  refine OffSeam.of_diff (hc.mono ?_) (hs.mono ?_)
  · intro z hz
    exact ⟨by_contra fun hn => hz.1.2 (subset_closure ⟨hz.1.1,hn⟩),
      fun hx => hz.2 (interior_subset hx)⟩
  intro z hz
  have hn : closure (g.sideBase U i) ⊆ Uᶜ := closure_minimal
    (fun _ hx h => hx.2 (subset_closure h)) hu.isClosed_compl
  exact (hi hz.1).resolve_left fun hw => hz.2 ⟨hw,fun he => hn he hz.1⟩

theorem OpeningDual.parts_seam (he : OpeningDual M g B U V)
    (h : g.Opens ∅ B U V) (hs : CurveCover g.seam) (hr : g.Regions)
    (hw : GeneralWindows B U V) : OffSeam (g.parts U V) (g.openedBase B) := by
  refine OffSeam.of_diff (((hs.union hr.hole).union (he.left.union he.right)).mono ?_)
    (hs.mono ?_)
  · intro z hz
    rcases hz.1 with (hj|hl)|hu
    · rcases h.middle hj with hb|hh
      · exact .inl (.inr ⟨by_contra fun hh => hz.2 ⟨hb.1,hh⟩,fun hi => hb.2 (interior_subset hi)⟩)
      exact .inl (.inl hh)
    · exact .inr (.inl ⟨hl.1,fun hc => hc.elim hz.2 (fun hu => hl.2 (subset_closure hu))⟩)
    exact .inr (.inr ⟨hu.1,fun hc => hc.elim hz.2 (fun hv => hu.2 (subset_closure hv))⟩)
  intro z hz
  have hu : closure U ⊆ Bᶜ :=
    closure_minimal (fun _ hu => disjoint_left.mp hw.base_left.symm hu) hw.base.isClosed_compl
  have hv : closure V ⊆ Bᶜ :=
    closure_minimal (fun _ hv => disjoint_left.mp hw.base_right.symm hv) hw.base.isClosed_compl
  refine (h.remainder ⟨hz.1.1,fun hh => hz.1.2 (subset_closure hh)⟩).resolve_left ?_
  rintro ((hl|hr)|hj)
  · exact hz.2 (.inl (.inr ⟨hl,fun ht => hu ht hz.1.1⟩))
  · exact hz.2 (.inr ⟨hr,fun ht => hv ht hz.1.1⟩)
  exact hz.2 (.inl (.inl hj))

theorem OpeningDual.right_parts_seam (he : OpeningDual M g B U V)
    (h : g.Opens ∅ B U V) (hs : CurveCover g.seam) (hr : g.Regions)
    (hw : GeneralWindows B U V) :
    OffSeam (g.joint ∪ g.wing true ∪ g.sideBase U false) (g.openedBase B ∪ V) := by
  have hv : OffSeam (g.wing true) (g.sideBase V true ∪ V) := by
    refine OffSeam.of_diff (hw.right_curve.mono ?_) (hs.mono ?_)
    · intro z hz
      exact ⟨by_contra fun hn => hz.2 (.inl ⟨hz.1,hn⟩),
        fun h => hz.2 (.inr (interior_subset h))⟩
    intro z hz
    exact (h.outlet (hz.1.resolve_left fun he => hz.2 he.1)).resolve_left hz.2
  rw [union_right_comm]
  refine OffSeam.trans ?_ ((he.parts_seam h hs hr hw).union (.refl V))
  rw [parts,union_assoc _ (g.sideBase V true)]
  exact (OffSeam.refl _).union hv

theorem OpeningDual.wing_windows (he : OpeningDual M g B U V) (hg : g.Cuts ∅)
    (hr : g.Regions) (ho : g.OpenSets) : Windows g.joint (g.wing false) (g.wing true) := by
  have hb : IsBounded g.joint := by
    simpa only [joint,collect,Finset.mem_coe,Finset.mem_range] using
      (isBounded_biUnion (Finset.range g.count).finite_toSet).mpr
        (fun k hk => (hr.base k (Finset.mem_range.mp hk)).2)
  exact ⟨collect_open ho.base,ho.wing false,ho.wing true,hb,he.wing false,he.wing true,
    (hg.central false).symm,(hg.central true).symm,hg.disjoint⟩

theorem OpeningDual.opened_windows (he : OpeningDual M g B U V)
    (hg : g.Cuts ∅) (h : g.Opens ∅ B U V) (hs : CurveCover g.seam)
    (hr : g.Regions) (ho : g.OpenSets) (hw : GeneralWindows B U V) :
    Windows (g.openedBase B) U V := by
  have ht := he.wing_windows hg hr ho
  have hb : IsBounded (g.parts U V) :=
    (ht.base_bound.union (ht.left_bound.subset sdiff_subset)).union
      (ht.right_bound.subset sdiff_subset)
  exact ⟨hw.base.sdiff isClosed_closure,hw.left,hw.right,
    (he.parts_seam h hs hr hw).symm.bounded hb,hw.left_bound,hw.right_bound,
    hw.base_left.mono_left sdiff_subset,hw.base_right.mono_left sdiff_subset,hw.gap⟩

theorem Opens.hole_bound (h : g.Opens ∅ B U V) (hr : g.Regions) (hw : GeneralWindows B U V)
    (hb : IsBounded (g.openedBase B)) : IsBounded g.hole ∨ IsBounded g.holeᶜ := by
  rcases hw.base_bound with h₁ | h₁
  · exact .inl (h₁.subset h.hole)
  right
  refine ((h₁.union hb).union hr.hole.bounded).subset ?_
  intro z hz
  by_cases hx : z ∈ B
  · by_cases hh : z ∈ closure g.hole
    · exact .inr ⟨hh,fun hi => hz (interior_subset hi)⟩
    exact .inl (.inr ⟨hx,hh⟩)
  exact .inl (.inl hx)

theorem Opens.hole_gap (h : g.Opens ∅ B U V) (hs : CurveCover g.seam)
    (ho : g.OpenSets) :
    Disjoint (closure g.hole) (closure (closure (g.openedBase B ∪ U ∪ g.hole))ᶜ) := by
  have hi : U ∪ B ⊆ closure (g.openedBase B ∪ U ∪ g.hole) := by
    rw [closure_union]
    rintro z (hu|hb)
    · exact .inl (subset_closure (.inr hu))
    exact or_iff_not_imp_right.mpr fun hn => subset_closure (.inl ⟨hb,hn⟩)
  have hd := h.deep
  rw [empty_union] at hd
  have hx := compl_subset_compl.mpr hi
  apply separated.closure _ hs ho.hole isClosed_closure.isOpen_compl
  rcases hd with h₁|h₁
  · exact .inl fun x hx' he =>
      ⟨(h₁ x hx' he).1,fun _ hy => (h₁ x hx' he).2 _ (hx hy)⟩
  exact .inr fun x hx' he => h₁ x (hx hx') he

end Gate
end UniqueCFT.Entropy.Sweep.Curve
end
