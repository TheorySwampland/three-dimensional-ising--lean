module

public import UniqueCFT.Lattice.Collar.Stage
public import UniqueCFT.Lattice.Collar.Outer

/-! The first side retained in an opening agrees with the intermediate
stage after filling only the rims of the two pads. The argument applies
to the guarded and to the full disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy.Sweep.Curve Metric Set Narrow Bornology

structure Radial (p : LineCut) (r t u ρ : ℝ) : Prop where
  valid : p.Valid
  x : p.x = across t u
  joint : p.joint = pair r t u ρ
  pads : ∀ k, IsOpen (p.base k)
  central : p.hole = hole r t u ρ
  opened : IsOpen p.B

variable {s r t η u ρ δ : ℝ} {z : ℂ} {p : LineCut} {U V : Set ℂ}

theorem Size.radial_plan (g : Size s r t η u ρ δ) : Radial g.plan r t u ρ :=
  ⟨g.valid,rfl,g.pair_eq,fun _ => isOpen_ball,rfl,g.base_open⟩

theorem Size.radial_outer (g : Size s r t η u ρ δ) (h : AcrossDisk r t u ρ U V) :
    Radial (g.outer U V) r t u ρ :=
  ⟨g.outer_valid h,rfl,g.pair_eq,fun _ => isOpen_ball,rfl,isOpen_ball⟩

def firstSide (p : LineCut) :=
  p.gate.inner.joint ∪ (p.gate.inner.wing false \ closure p.U)

namespace Radial
variable (h : Radial p r t u ρ)
include h

theorem inner_joint : p.gate.inner.joint = pair r t u ρ := by
  have he : p.gate.inner.base = p.base := funext fun k => (h.pads k).interior_eq
  rw [Gate.joint,he]
  exact h.joint

theorem wing_bound (i : Bool) : IsBounded (p.gate.inner.wing i) := by
  apply (isBounded_closedBall (x := (0:ℂ)) (r := p.R)).subset
  intro z hz
  have hm : z ∈ p.wing i := interior_subset hz
  exact mem_closedBall_zero_iff.mpr (h.valid.support_le hm.1)

theorem left (hz : z ∈ p.gate.inner.wing false) :
    z ∈ p.U ∪ (p.B \ p.hole) := by
  have hm : z ∈ p.wing false := interior_subset hz
  rcases hm.1 with (hu|hv)|hb
  · exact .inl hu
  · exact ((h.valid.outlet _ hv).asymm hm.2.2).elim
  exact .inr hb

theorem right (hz : z ∈ p.gate.inner.wing true) :
    z ∈ p.V ∪ (p.B \ p.hole) := by
  have hm : z ∈ p.wing true := interior_subset hz
  rcases hm.1 with (hu|hv)|hb
  · exact ((h.valid.inlet _ hu).asymm (neg_pos.mp hm.2.2)).elim
  · exact .inl hv
  exact .inr hb

theorem side_open : IsOpen (firstSide p) := by
  rw [firstSide,h.inner_joint]
  exact (pair_open _ _ _ _).union (isOpen_interior.sdiff isClosed_closure)

theorem side_subset : firstSide p ⊆ stage r t u p.B false ρ := by
  rw [firstSide,h.inner_joint]
  refine union_subset subset_union_left ?_
  rintro z ⟨hz,hn⟩
  have he := (h.left hz).resolve_left (fun h => hn (subset_closure h))
  have hm : z ∈ p.wing false := interior_subset hz
  have hj := hm.2.1
  rw [h.joint] at hj
  rw [h.central] at he
  refine .inr ⟨⟨he.1,fun h' => he.2 ⟨h',hj⟩⟩,?_⟩
  have hx := hm.2.2
  rw [LineCut.coord,h.x] at hx
  exact hx

theorem side_seam : CurveCover (stage r t u p.B false ρ \ firstSide p) := by
  rw [firstSide,h.inner_joint]
  apply (pair_curve _ _ _ _).mono
  rintro z ⟨hz,hn⟩
  have he := hz.resolve_left (fun h => hn (.inl h))
  refine ⟨by_contra fun hh => hn (.inr ⟨?_,?_⟩),fun hi => hn (.inl (interior_subset hi))⟩
  · let W := (p.B \ closedBall (0:ℂ) (r-ρ)) ∩ flank t u false
    have ho : IsOpen W := (h.opened.sdiff isClosed_closedBall).inter
      (isOpen_lt continuous_const (cont_across t u false))
    have hs : W \ closure (pair r t u ρ) ⊆ p.wing false := by
      rintro w ⟨hw,hm⟩
      refine ⟨.inr ⟨hw.1.1,?_⟩,fun h' => hm (subset_closure (h.joint ▸ h')),?_⟩
      · rw [h.central]
        exact fun h' => hw.1.2 h'.1
      rw [LineCut.coord,h.x]
      exact hw.2
    exact interior_maximal hs (ho.sdiff isClosed_closure) ⟨he,hh⟩
  have hs : closure p.U ⊆ p.Bᶜ :=
    closure_minimal (disjoint_left.mp h.valid.left) h.opened.isClosed_compl
  exact fun h => hs h he.1.1

end Radial
end UniqueCFT.Geometry.Collar.Band
end
