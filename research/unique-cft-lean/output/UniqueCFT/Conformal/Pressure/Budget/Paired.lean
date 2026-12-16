module

public import UniqueCFT.Conformal.Pressure.Budget.Frame
public import UniqueCFT.Entropy.WordSpatial
public import UniqueCFT.Entropy.Pulse.RailJoin

/-! Compact interior tests on the opposite rail and its caps. The two
families are paired before the physical change of frame, so no matrix
approximation for arbitrary disconnected open sets is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Pulse
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Net H} {U V : Set Point}
    {a L ρ s x : ℝ} {i : Rails a L}

def paired [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    (hu : IsOpen U) (hv : IsOpen V) (d : CompactTests N U) (e : CompactTests N V)
    (h : Apart (N.alg U) (N.alg V)) : CompactTests N (U ∪ V) where
  seq n := join (d.seq n) (e.seq n)
  matrices := by rw [alg_union N hu hv]; exact d.matrices.parallel e.matrices h
  support n := by
    obtain ⟨A,ha,hA,h₁⟩ := d.support n
    obtain ⟨B,hb,hB,h₂⟩ := e.support n
    exact ⟨A ∪ B,ha.union hb,union_subset_union hA hB,
      join_le.mpr ⟨h₁.trans (N.mono subset_union_left),h₂.trans (N.mono subset_union_right)⟩⟩

def mapped (K : Kinematics G) (p : Platform i 128 ρ s x)
    (hu : IsOpen U) (d : CompactTests G.net U) : CompactTests G.net (p.F '' U) where
  seq n := conjugate (frame K p) (d.seq n)
  matrices := by rw [← frame_image K p hu]; exact d.matrices.conjugate _
  support n := by
    obtain ⟨A,ha,hA,he⟩ := d.support n
    obtain ⟨B,hb,h₁,h₂⟩ := exists_compact_between ha hu hA
    refine ⟨p.F '' B,hb.image p.F.continuous,image_mono h₂,?_⟩
    have ht := conjugate_mono (frame K p) (he.trans (G.net.mono h₁))
    rw [frame_image K p isOpen_interior] at ht
    exact ht.trans (G.net.mono (image_mono interior_subset))

def plateTests [TopologicalSpace.SeparableSpace H]
    (K : Kinematics G) (v : Vacuum G.vacuum) (t : RailTests G.net a L)
    (p : Platform i 128 ρ s x) (hg : i.Guarded) :
    CompactTests G.net (p.F '' (i.lower ∪ tails a L)) := by
  have : Nontrivial H := ⟨G.vacuum,0,fun h => by have hu := v.unit; simp [h] at hu⟩
  exact mapped K p (i.open_lower.union (open_tails a L))
    (paired i.open_lower (open_tails _ _) (t.lower ⟨i,hg⟩).some t.cap.some
      ((t.data G.locality).lower_cap ⟨i,hg⟩))

end UniqueCFT.Entropy.Pressure.Budget
end
