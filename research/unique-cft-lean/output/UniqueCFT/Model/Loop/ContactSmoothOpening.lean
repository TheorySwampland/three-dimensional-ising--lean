module

public import UniqueCFT.Lattice.Loop.ContactSmoothGate
public import UniqueCFT.Lattice.Loop.ContactSmoothInset
public import UniqueCFT.Model.Loop.ContactExcise
public import UniqueCFT.Model.Loop.ContactTight
public import UniqueCFT.Model.Loop.ContactEdge
public import UniqueCFT.Model.Loop.Reverse

/-! Exact duality on the exterior, on the unbounded channel, and
at every stage of putting the tight arms back. The inner boundaries
move by contraction of the four filled central shapes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size

open Set Metric Curve Narrow Tight Bornology GNS.Spectrum Pulse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {L ρ r : ℝ} (s : Size L ρ r) (h : FixedArmLimit hμ hR α t)

include s

theorem shapes (m : ℝ) (o : Bool) (A : Set Bool) :
    ∃ X c, IsOpen X ∧ CurveCover (frontier X) ∧ Inset X c ∧
      closure X = closure (innerBase m L ρ o ∪ ⋃ i ∈ A,
        if i then tightPiece m L ρ o true else tightPiece m L ρ o false) := by
  have he : closure (shape m L ρ o A) = closure (raw m L ρ o A) := by
    refine Subset.antisymm ?_ (closure_mono (raw_shape s.pos))
    exact (closure_without_seam (shape_open _ _ _ _ _) (shape_diff s m o A)).trans
      (closure_mono fun _ hz => by_contra fun hh => hz.2 ⟨hz.1,hh⟩)
  refine ⟨_,_,shape_open _ _ _ _ _,?_,shape_inset s m o A,?_⟩
  · have hc (i : Bool) : CurveCover (frontier (⋃ _ : i ∈ A, tightPiece m L ρ o i)) := by
      by_cases hi : i ∈ A
      · simpa [hi] using tightPiece_cover (m := m) s.range s.pos s.small o i
      simp only [hi,iUnion_of_empty,frontier_empty]
      exact .empty
    have hh : raw m L ρ o A =
        innerBase m L ρ o ∪ ((⋃ _ : false ∈ A, tightPiece m L ρ o false) ∪
          (⋃ _ : true ∈ A, tightPiece m L ρ o true)) := by
      ext z
      simp only [raw,mem_union,mem_iUnion,Bool.exists_bool]
    have hu : CurveCover (frontier (raw m L ρ o A)) := by
      rw [hh]
      exact Reverse.cover_union (innerBase_cover s.range s.pos s.small o)
        (Reverse.cover_union (hc false) (hc true))
    exact hu.mono fun _ hz => ⟨he.subset hz.1,fun hi => hz.2 (interior_mono (raw_shape s.pos) hi)⟩
  have hh (i : Bool) : (if i then tightPiece m L ρ o true else tightPiece m L ρ o false) =
      tightPiece m L ρ o i := by cases i <;> rfl
  simp only [hh]
  exact he

def envelope (m L ρ r : ℝ) (o : Bool) := (closure (interior (room m L ρ r o)ᶜ))ᶜ

omit s in
theorem envelope_bounds (m L ρ r : ℝ) (o : Bool) :
    room m L ρ r o ⊆ envelope m L ρ r o ∧ envelope m L ρ r o ⊆ closure (room m L ρ r o) := by
  rw [envelope,interior_compl,← interior_compl,compl_compl]
  exact ⟨(room_open _ _ _ _ _).subset_interior_iff.mpr subset_closure,interior_subset⟩

include h

theorem room_exact (m : ℝ) (o : Bool) :
    Exact (planeNet (completedGround hμ hR).net) (room m L ρ r o) := by
  have hn : (room m L ρ r o).Nonempty :=
    ⟨_,s.inside_room m o (subset_closure (Or.inl (Or.inr (middle_base s m o))))⟩
  exact GNS.outer_exact (h.outer_inset (room_open _ _ _ _ _) (s.room_bounded m o) hn
    (s.room_inset m o))

theorem envelope_exact (m : ℝ) (o : Bool) :
    Exact (planeNet (completedGround hμ hR).net) (envelope m L ρ r o) := by
  obtain ⟨hi,hu⟩ := envelope_bounds m L ρ r o
  rw [Exact,Subset.antisymm (closure_minimal hu isClosed_closure) (closure_mono hi)]
  exact (s.room_exact h m o).trans ((GNS.completed_local hμ hR).isotone hi)

theorem smooth_opened (m : ℝ) (o : Bool) :
    ExactUnions (planeNet (completedGround hμ hR).net)
      ((s.smoothGate m o).inner.openedBase (interior (closure (tightWhole m L ρ o))ᶜ))
      (interior (tightPiece m L ρ o false)) (interior (tightPiece m L ρ o true)) := by
  let D := envelope m L ρ r o
  have hw := tight_windows (m := m) s.range s.pos s.small o
  have hx : tightWhole m L ρ o = innerBase m L ρ o ∪ tightPiece m L ρ o false ∪
      tightPiece m L ρ o true := by rw [tightWhole,union_comm (tightPiece m L ρ o false)]
  have hi : closure (innerBase m L ρ o ∪ tightPiece m L ρ o false ∪
      tightPiece m L ρ o true) ⊆ D := by
    rw [← hx]
    exact (s.inside_room m o).trans (envelope_bounds _ _ _ _ _).1
  have he : (s.smoothGate m o).inner.openedBase (interior (closure (tightWhole m L ρ o))ᶜ) =
      D \ closure (innerBase m L ρ o ∪ tightPiece m L ρ o false ∪ tightPiece m L ρ o true) := by
    rw [Gate.openedBase,isClosed_closure.isOpen_compl.interior_eq,← hx]
    ext z
    exact and_comm
  rw [he,hw.left.interior_eq,hw.right.interior_eq]
  exact h.exact_reverse_cutout hw (innerBase_cover s.range s.pos s.small o)
    (tightPiece_cover s.range s.pos s.small o false)
    (tightPiece_cover s.range s.pos s.small o true) isClosed_closure.isOpen_compl
    ((s.room_bounded m o).closure.subset (envelope_bounds _ _ _ _ _).2)
    hi (s.envelope_exact h m o) (s.shapes m o)

theorem smooth_opening (m : ℝ) (o : Bool) :
    Gate.OpeningDual (planeNet (completedGround hμ hR).net) (s.smoothGate m o).inner
      (interior (closure (tightWhole m L ρ o))ᶜ)
      (interior (tightPiece m L ρ o false)) (interior (tightPiece m L ρ o true)) := by
  have hq := s.smooth_valid m o
  have hc := s.smooth_regions m o
  have hw := tight_windows (m := m) s.range s.pos s.small o
  refine ⟨hq.open_wing,hq.inlet_direct hc isClosed_closure.isOpen_compl hw.left,
    hq.outlet_direct hc isClosed_closure.isOpen_compl hw.right,?_,s.smooth_opened h m o,?_⟩
  · change Exact _ (interior (room m L ρ r o)ᶜ)
    rw [interior_compl]
    exact (s.room_exact h m o).outside
  rw [isClosed_closure.isOpen_compl.interior_eq,hw.left.interior_eq,hw.right.interior_eq,
    tightWhole,union_comm (tightPiece m L ρ o false)]
  exact GNS.exact_reverse hμ hR (hw.general (innerBase_cover s.range s.pos s.small o)
    (tightPiece_cover s.range s.pos s.small o false) (tightPiece_cover s.range s.pos s.small o true))
    (GNS.regular_exact (tight_regular_unions h s.range s.pos s.small o))

end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size
end
