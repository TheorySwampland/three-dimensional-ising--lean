module

public import UniqueCFT.Conformal.Pressure.Side
public import UniqueCFT.Entropy.Pulse.Short.Budget
import Mathlib.Topology.UrysohnsLemma

/-! The maximum of a constant family of local densities is unchanged
by gluing the compact support. Thus the price never depends on the
number of patches or the length of the rail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : VonNeumannAlgebra H} {b : Profile} {L : Set ℝ} {C : ℝ}

theorem PatchDensity.uniform (hΩ : ‖G.vacuum‖ = 1) (hb : Apart (oppositeCut G.net b) X)
    (hc : IsCompact L) (hC : 0 ≤ C)
    (h : ∀ x ∈ L, ∃ I : Set ℝ, IsOpen I ∧ x ∈ I ∧ PatchDensity G X b I C) :
    PatchDensity G X b L C := by
  classical
  have hex (x : L) : ∃ (V U : Set ℝ) (p : Profile), IsOpen V ∧ x.val ∈ V ∧
      PatchDensity G X b U C ∧ Continuous p ∧ (∀ y, p y ∈ Icc (0:ℝ) 1) ∧
      EqOn p 0 Uᶜ ∧ EqOn p 1 V := by
    obtain ⟨U,hu,hx,hd⟩ := h x x.property
    obtain ⟨T,ht,hc',hs⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hx)
    obtain ⟨p,h₀,h₁,hr⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hc'
      (disjoint_compl_left_iff_subset.mpr hs)
    exact ⟨interior T,U,p,isOpen_interior,mem_interior_iff_mem_nhds.mpr ht,hd,
      p.continuous,hr,h₀,h₁.mono interior_subset⟩
  choose V U p ho hi hd hp hr hz he using hex
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover V ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hi _⟩)
  suffices hh : PatchDensity G X b (⋃ i ∈ t, V i) C from hh.shrink ht
  clear ht
  induction t using Finset.induction_on with
  | empty => simpa using (PatchDensity.empty G X b).enlarge hC
  | @insert i t _ ih =>
    rw [Finset.set_biUnion_insert]
    simpa only [max_self] using (hd i).union ih hΩ hb (hp i) (hr i) (hz i) (he i)

end UniqueCFT.Entropy.Pressure
end
