module

public import UniqueCFT.Geometry.Pulse.Station.Frame
public import UniqueCFT.Geometry.Pulse.RailSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Outward deformations leave all four fixed semicircles on a common
spacelike section. A positive shoulder between the support and each
cut makes the changing part uniformly separated from the fixed frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Station

open Wedge Set

variable {R L K x y u : ℝ} {b c : ℝ → ℝ}

def thread (u : ℝ) (F : ℝ → ℝ) (z : ℝ) : Point := (F z,z,u)

theorem Travel.adjusted (t : Travel R L K b c) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L)
    (hu : u = R ∨ u = -R) (e : ℝ ≃o ℝ) (F G : ℝ → ℝ)
    (he : ∀ a, edge R b c u a = thread u F (e a))
    (hg : Continuous G)
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ z, z ≤ e x + ε ∨ e y - ε ≤ z → G z = F z)
    (hm : ∀ z w, w ∈ Icc (-R) R → 0 ≤ (F z-G z)*(w-u)) :
    Slice.Bound (frame R L b c x y) (range (thread u G)) := by
  have hh := t.frame_edge hx hy hu
  have hr : range (edge R b c u) = range (thread u F) := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,(he a).symm⟩
    rintro ⟨a,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective a
    exact ⟨a,he a⟩
  rw [hr] at hh
  obtain ⟨ε,hε,hc⟩ := hc
  apply hh.adjust (a := e x+ε) (b := e y-ε) (frame_compact _ _ _ _ _ _)
    (show Continuous (thread u G) by unfold thread; fun_prop)
  · intro z hn
    have hs : ¬(z ≤ e x+ε ∨ e y-ε ≤ z) := fun hz => hn (by rw [thread,thread,hc z hz])
    exact ⟨le_of_not_ge (fun h => hs (.inl h)),le_of_not_ge (fun h => hs (.inr h))⟩
  · intro p hp z hz hpz
    subst p
    have hlo : e x < z := (lt_add_of_pos_right _ hε).trans_le hz.1
    have hhi : z < e y := hz.2.trans_lt (sub_lt_self _ hε)
    have hi (a : ℝ) (ha : thread u F z = edge R b c u a) : z = e a :=
      congrArg (fun q => q.2.1) (ha.trans (he a))
    rcases frame_boundary hp hu rfl with h|h|h|h
    · exact hlo.not_ge ((hi _ h).le.trans (e.monotone hx.1))
    · exact hlo.ne' (hi _ h)
    · exact hhi.ne (hi _ h)
    exact hhi.not_ge ((e.monotone hy.2).trans (hi _ h).ge)
  intro p hp z _
  simp only [thread,Slice.square]
  linarith only [hm z _ (frame_height hp)]

def upper {R L : ℝ} (i : Rails (2*R) L) := thread R (fun z => R-i.g z)

def lower {R L : ℝ} (i : Rails (2*R) L) := thread (-R) (fun z => R-i.k z)

theorem threads {i : Rails (2*R) L} (hi : i.Guarded) :
    Slice.Bound (range (upper i) ∪ range (lower i)) (range (upper i) ∪ range (lower i)) := by
  obtain ⟨f,hf⟩ := hi.exists_slice
  have ht : ∀ p ∈ range (upper i) ∪ range (lower i), railFrame R p ∈ f.graph := by
    rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
    · apply hf
      left
      exact ⟨z,by simp [railFrame,upper,thread]⟩
    apply hf
    right
    exact ⟨z,by simp only [railFrame,lower,thread,Prod.mk.injEq]; exact ⟨by ring,trivial,by ring⟩⟩
  obtain ⟨C,hC,h⟩ := f.bound
  refine ⟨C,hC,fun p hp q hq => ?_⟩
  have hs : Slice.square (railFrame R p) (railFrame R q) = Slice.square p q := by
    simp only [Slice.square,railFrame]
    ring
  have hr (p : Point) : time (railFrame R p) = time p := by
    simp only [time,railFrame]
    ring
  simpa only [hs,hr] using h _ (ht p hp) _ (ht q hq)

theorem Travel.section (t : Travel R L K b c) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L)
    (hxy : x ≤ y) {i : Rails (2*R) L} (hi : i.Guarded)
    (hu : Slice.Bound (frame R L b c x y) (range (upper i)))
    (hd : Slice.Bound (frame R L b c x y) (range (lower i))) :
    ∃ f : Slice, range (upper i) ⊆ f.graph ∧ range (lower i) ⊆ f.graph ∧
      frame R L b c x y ⊆ f.graph := by
  obtain ⟨f,hf⟩ := ((t.frame_bound hx hy hxy).union (threads hi) (hu.union_right hd)).slice
  exact ⟨f,fun _ h => hf (.inr (.inl h)),fun _ h => hf (.inr (.inr h)),fun _ h => hf (.inl h)⟩

end UniqueCFT.Geometry.Pulse.Station
end
