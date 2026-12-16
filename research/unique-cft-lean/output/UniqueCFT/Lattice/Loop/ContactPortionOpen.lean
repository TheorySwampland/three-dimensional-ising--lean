module

public import UniqueCFT.Lattice.Loop.ContactPortion
import Mathlib.Tactic.Linarith

/-!
Away from the free boundaries the support is exhausted by its central
pieces and the wing on the indicated side. A far portion without the
central pieces automatically lies outside their entire width.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Narrow

variable {s : State} {p : LineCut} {a b : ℝ} {i : Bool} {z : ℂ}

private theorem closed_component (hp : z ∈ closure p.joint) :
    ∃ k < p.count, z ∈ closure (p.base k) := by
  have he : p.joint = ⋃ k ∈ (↑(Finset.range p.count) : Set ℕ), p.base k := by
    simp only [joint,collect,Finset.mem_coe,Finset.mem_range]
  rw [he,(Finset.range p.count).finite_toSet.closure_biUnion] at hp
  obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hp
  exact ⟨k,Finset.mem_range.mp hk,hz⟩

private theorem joint_away (hz : z ∈ closure p.joint)
    (he : z ∉ collect (fun k => frontier (p.base k)) p.count) : z ∈ p.gate.inner.joint := by
  obtain ⟨k,hk,hz⟩ := closed_component hz
  exact mem_iUnion₂.mpr ⟨k,hk,by_contra fun hn => he (mem_iUnion₂.mpr ⟨k,hk,hz,hn⟩)⟩

private theorem wing_or_joint (hz : z ∈ closure p.support) (hp : 0 < p.coord i z) :
    z ∈ closure (p.wing i) ∪ closure p.joint := by
  have hi : p.support ⊆ {w | p.coord i w ≤ 0} ∪ (closure (p.wing i) ∪ closure p.joint) := by
    intro w hw
    by_cases h : w ∈ p.joint
    · exact Or.inr (Or.inr (subset_closure h))
    exact or_iff_not_imp_left.mpr fun he => Or.inl (subset_closure ⟨hw,h,lt_of_not_ge he⟩)
  exact (closure_minimal hi ((isClosed_le (p.continuous_coord i) continuous_const).union
    (isClosed_closure.union isClosed_closure)) hz).resolve_left hp.not_ge

private theorem has_central (hs : s.Fits) (h : p.Bend a b) (hv : (p.flex h).Valid)
    (hj : z ∈ p.joint) (hx : (s.part i).strict a b (p.coord i z)) : s.joint = true := by
  rcases hs with hs|hs
  · exact hs
  rcases hs i with he|he
  · rw [he] at hx
    exact False.elim hx.2
  rw [he] at hx
  have hu : b < p.coord i z := hx.2
  have hl : (p.flex h).coord i z ≤ p.ρ := by
    apply (le_abs_self _).trans
    rw [coord,abs_orient]
    exact hv.narrow _ hj
  rw [flex_coord] at hl
  have hh := h.strict hu
  rw [h.map_b] at hh
  exfalso
  linarith only [hh,hl,p.pos]

theorem State.interior_closure (hs : s.Fits) (h : p.Bend a b) (hv : (p.flex h).Valid)
    (hr : (p.flex h).gate.Regions) (hi : z ∈ interior (closure p.support))
    {i : Bool} (hx : (s.part i).strict a b (p.coord i z)) :
    z ∈ interior (closure (s.area (p.flex h).gate.inner)) := by
  let S := interior (closure p.support) ∩ {w | (s.part i).strict a b (p.coord i w)}
  have ho : IsOpen S := isOpen_interior.inter ((s.part i).opened p i a b)
  have hw : CurveCover (frontier (p.wing i)) := by
    rw [← flex_wing h]
    exact hr.wing i
  have hc : CurveCover (collect (fun k => frontier (p.base k)) p.count) :=
    Gate.curve_collect fun k hk => (hr.base k hk).1
  refine interior_maximal (show S ⊆ closure (s.area (p.flex h).gate.inner) from ?_) ho ⟨hi,hx⟩
  refine subset_closure.trans ((closure_without_seam ho (hw.union hc)).trans ?_)
  apply closure_minimal _ isClosed_closure
  rintro w ⟨⟨ht,hu⟩,hf⟩
  rcases wing_or_joint (interior_subset ht) hu.1 with hg|hg
  · have hw' : w ∈ interior (p.wing i) := by_contra fun hn => hf (Or.inl ⟨hg,hn⟩)
    exact closure_mono (s.part_area _ i) (h.area_lower hw' hu)
  have hj := joint_away hg (fun hn => hf (Or.inr hn))
  exact subset_closure (State.central _ (has_central hs h hv
    (p.gate.inner_joint_subset hj) hu) hj)

theorem State.interior_central (h : p.Bend a b) (hr : (p.flex h).gate.Regions)
    (hs : s.joint = true) (hz : z ∈ interior (closure p.joint)) :
    z ∈ interior (closure (s.area (p.flex h).gate.inner)) := by
  have hc : CurveCover (collect (fun k => frontier (p.base k)) p.count) :=
    Gate.curve_collect fun k hk => (hr.base k hk).1
  have ht := closure_without_seam isOpen_interior hc (A := interior (closure p.joint))
  have he : interior (closure p.joint) ⊆ closure (s.area (p.flex h).gate.inner) :=
    subset_closure.trans (ht.trans (closure_mono fun _ hw =>
      State.central _ hs (joint_away (interior_subset hw.1) hw.2)))
  exact interior_maximal he isOpen_interior hz

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
