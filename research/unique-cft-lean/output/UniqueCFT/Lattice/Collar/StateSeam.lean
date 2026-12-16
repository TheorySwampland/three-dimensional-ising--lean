module

public import UniqueCFT.Lattice.Collar.StatePart

/-! Every fitted gate state has an open representative built out of
the two pads and the strict transverse bands. The exceptional curves
are the pad rims, the four level segments and the original seam. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Narrow Entropy.Sweep.Curve

variable {p : LineCut} {r t u ρ a b : ℝ} {s : LineCut.State}
  {z : ℂ} {i : Bool} {E : Set ℂ}

theorem stateArea_iff : z ∈ stateArea r t u ρ a b E s ↔
    (s.joint = true ∧ z ∈ pair r t u ρ) ∨
      ∃ i, z ∈ pieceArea r t u ρ a b E (s.part i) i := by
  simp only [stateArea,mem_union,Bool.exists_bool,LineCut.State.part,
    Bool.false_eq_true,ite_true,ite_false]
  split <;> simp_all only [mem_empty_iff_false] <;> tauto

namespace Radial

variable (h : Radial p r t u ρ)
include h

theorem support_outside (hz : z ∈ p.wing i) :
    z ∈ (p.U ∪ p.V ∪ p.B) \ closedBall (0:ℂ) (r-ρ) := by
  refine ⟨hz.1.imp_right (fun hh => hh.1),fun hx => ?_⟩
  have hh : z ∈ p.hole := by
    rw [h.central,hole,← h.joint]
    exact ⟨hx,hz.2.1⟩
  rcases hz.1 with (hu|hv)|hb
  · exact disjoint_left.mp h.valid.left hu (h.valid.hole hh)
  · exact disjoint_left.mp h.valid.right hv (h.valid.hole hh)
  exact hb.2 hh

theorem inside_wing (ho : IsOpen (p.U ∪ p.V ∪ p.B))
    (hz : z ∈ (p.U ∪ p.V ∪ p.B) \ closedBall (0:ℂ) (r-ρ))
    (hp : 0 < orient i (across t u z)) (hn : z ∉ closure (pair r t u ρ)) :
    z ∈ interior (p.wing i) := by
  let F := ((p.U ∪ p.V ∪ p.B) \ closedBall (0:ℂ) (r-ρ)) ∩ flank t u i
  have hf : IsOpen F := (ho.sdiff isClosed_closedBall).inter
    (isOpen_lt continuous_const (cont_across t u i))
  refine interior_maximal ?_ (hf.sdiff isClosed_closure) ⟨⟨hz,hp⟩,hn⟩
  rintro w ⟨⟨⟨hw,hb⟩,he⟩,hc⟩
  refine ⟨hw.imp_right (fun hw' => ⟨hw',?_⟩),fun hh => hc (subset_closure (h.joint ▸ hh)),?_⟩
  · rw [h.central]
    exact fun hh => hb hh.1
  rw [LineCut.coord,h.x]
  exact he

theorem active_at_pad (H : p.Bend a b) (hs : s.Fits) (hz : z ∈ pair r t u ρ)
    (hc : accepts (s.part i) a b (orient i (across t u z))) :
    s.joint = true := by
  apply hs.elim id
  intro h'
  rcases h' i with he|he
  · rw [he] at hc
    exact hc.elim
  rw [he,← h.x] at hc
  have ht : b < orient i (p.x z) := hc
  have hn := h.valid.narrow z (h.joint.symm ▸ hz)
  have hu := le_abs_self (orient i (p.x z))
  rw [abs_orient] at hu
  exact (show False by linarith only [ht,hn,hu,H.low,H.lt,p.pos]).elim

theorem state_seam (g : Sector t u) (H : p.Bend a b) (hs : s.Fits)
    (ho : IsOpen (p.U ∪ p.V ∪ p.B)) (he : OffSeam (p.U ∪ p.V ∪ p.B) E) :
    OffSeam (s.area (p.flex H).gate.inner) (stateArea r t u ρ a b E s) := by
  obtain ⟨Γ,hΓ,hE⟩ := he
  have hc (c : ℝ) : CurveCover {z | |across t u z| = c ∧ ‖z‖ ≤ p.R} := by
    refine ((g.level p.R c).union (g.level p.R (-c))).mono ?_
    intro z hz
    rcases abs_choice (across t u z) with hv|hv
    · exact .inl ⟨hv.symm.trans hz.1,hz.2⟩
    exact .inr ⟨by linarith only [hv,hz.1],hz.2⟩
  refine ⟨_,(hΓ.union (pair_curve r t u ρ)).union ((hc a).union (hc b)),?_⟩
  intro z hz
  have hv := hE z (fun hh => hz (.inl (.inl hh)))
  have hj : (p.flex H).gate.inner.joint = pair r t u ρ := h.inner_joint
  have ht (i : Bool) (hw : z ∈ interior (p.wing i)) :
      z ∈ (s.part i).area (p.flex H).gate.inner i ↔
        accepts (s.part i) a b (orient i (across t u z)) := by
    have hx : p.coord i = fun z => orient i (across t u z) := by funext w; rw [LineCut.coord,h.x]
    have hd := h.valid.support_le (interior_subset hw).1
    have hl : p.coord i z ≠ a := by
      intro ha
      have hn : 0 < p.coord i z := (interior_subset hw).2.2
      rw [hx] at ha hn
      exact hz (.inr (.inl ⟨by rw [← abs_orient i,abs_of_pos hn]; exact ha,hd⟩))
    have hu : p.coord i z ≠ b := by
      intro hb
      have hn : 0 < p.coord i z := (interior_subset hw).2.2
      rw [hx] at hb hn
      exact hz (.inr (.inr ⟨by rw [← abs_orient i,abs_of_pos hn]; exact hb,hd⟩))
    rw [accepts_iff H _ (by rw [hx]; exact cont_across t u i) hw hl hu,hx]
  rw [stateArea_iff]
  constructor
  · intro ha
    rcases LineCut.State.cases_area ha with ⟨hs',hz'⟩|⟨i,hi⟩
    · exact .inl ⟨hs',hj ▸ hz'⟩
    have h₁ := area_wing H _ hi
    have h₂ : z ∈ p.wing i := interior_subset h₁
    have h₃ := h.support_outside h₂
    have hh := h₂.2.2
    rw [LineCut.coord,h.x] at hh
    exact .inr ⟨i,⟨hv.mp h₃.1,h₃.2⟩,hh,(ht i h₁).mp hi⟩
  · rintro (⟨hs',hz'⟩|⟨i,hi⟩)
    · exact LineCut.State.central _ hs' (hj.symm ▸ hz')
    by_cases hp : z ∈ pair r t u ρ
    · exact LineCut.State.central _ (h.active_at_pad H hs hp hi.2.2) (hj.symm ▸ hp)
    have hn : z ∉ closure (pair r t u ρ) :=
      fun hh => hz (.inl (.inr ⟨hh,fun hw => hp (interior_subset hw)⟩))
    have hw := h.inside_wing ho ⟨hv.mpr hi.1.1,hi.1.2⟩ hi.2.1 hn
    exact s.part_area _ i ((ht i hw).mpr hi.2.2)

end Radial
end UniqueCFT.Geometry.Collar.Band
end
