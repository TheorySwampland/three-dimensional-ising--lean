module

public import UniqueCFT.Entropy.Pulse.Tests
public import UniqueCFT.Geometry.Pulse.Open
import Mathlib.Tactic.Linarith

/-!
# Interior reserve for spatial tests

Compactly supported matrix tests leave a cyclic subregion whenever a
single point of the open region can see the compact support spacelike.
A common spacelike point of the boundary suffices for all compact supports.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {V K : Set Point} {Ω : H} {p q : Point}

theorem reverse_spacelike (h : spacelike p q) : spacelike q p := by
  unfold spacelike at *
  linarith only [h]

theorem compact_reserve (hV : IsOpen V) (hK : IsCompact K)
    (hp : p ∈ V) (hs : ∀ y ∈ K, spacelike y p) :
    ∃ U W : Set Point, IsOpen U ∧ IsOpen W ∧ K ⊆ U ∧ W ⊆ V ∧ W.Nonempty ∧
      ∀ x ∈ U, ∀ y ∈ W, spacelike x y := by
  have ho := isOpen_spacelike_family hK (continuous_id (X := Point))
  obtain ⟨B,hB,hpi,hsub⟩ := exists_compact_subset (hV.inter ho)
    ⟨hp, fun y hy => reverse_spacelike (hs y hy)⟩
  exact ⟨_, interior B, isOpen_spacelike_family hB continuous_id, isOpen_interior,
    fun x hx y hy => reverse_spacelike ((hsub hy).2 x hx),
    fun _ hy => (hsub (interior_subset hy)).1, ⟨p, hpi⟩,
    fun _ hx _ hy => hx _ (interior_subset hy)⟩

def CompactTests.toInterior (a : CompactTests N V) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (ho : IsOpen V) (he : Cyclic (N.alg V).commutant Ω)
    (hreserve : ∀ K, IsCompact K → K ⊆ V → ∃ p ∈ V, ∀ y ∈ K, spacelike y p) :
    Interior Ω (N.alg V) where
  seq := a.seq
  matrix := a.matrices
  exterior := he
  reserve i := by
    obtain ⟨K,hK,hV,hA⟩ := a.support i
    obtain ⟨p,hp,hpK⟩ := hreserve K hK hV
    obtain ⟨U,W,hU,hW,hKU,hWV,hw,hs⟩ := compact_reserve ho hK hp hpK
    have ha : Apart (N.alg W) (N.alg U) := hl U W hU hW hs
    exact ⟨_, N.mono hWV, ha.mono le_rfl (hA.trans (N.mono hKU)), hc W hW hw⟩

theorem CompactTests.test (h : CompactTests N V) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (ho : IsOpen V) (he : Cyclic (N.alg V).commutant Ω)
    (hreserve : ∀ K, IsCompact K → K ⊆ V → ∃ p ∈ V, ∀ y ∈ K, spacelike y p) :
    (spatialGain Ω).test (N.alg V) := by
  exact Or.inr ⟨h.toInterior hl hc ho he hreserve⟩

theorem CompactTests.test_of_rim (h : CompactTests N V) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (ho : IsOpen V) (he : Cyclic (N.alg V).commutant Ω)
    (hp : p ∈ closure V) (hs : ∀ y ∈ V, spacelike y p) :
    (spatialGain Ω).test (N.alg V) := by
  refine h.test hl hc ho he ?_
  intro K hK hV
  have hu := isOpen_spacelike_family hK (continuous_id (X := Point))
  obtain ⟨x,hx,hxV⟩ := mem_closure_iff.mp hp _ hu
    (fun y hy => reverse_spacelike (hs y (hV hy)))
  exact ⟨x,hxV,fun y hy => reverse_spacelike (hx y hy)⟩

theorem CompactTests.empty (h : CompactTests N ∅) (Ω : H) :
    (spatialGain Ω).test (N.alg ∅) := by
  have hs : N.alg ∅ = h.seq 0 := le_antisymm
    (N.generate ∅ _ isOpen_empty fun _ hp => False.elim hp) (h.matrices.subset _)
  exact Or.inl (hs.symm ▸ h.matrices.factor 0)

variable [TopologicalSpace.SeparableSpace H]

theorem LocallyApproximable.test (h : LocallyApproximable N V) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (ho : IsOpen V) (he : Cyclic (N.alg V).commutant Ω)
    (hreserve : ∀ K, IsCompact K → K ⊆ V → ∃ p ∈ V, ∀ y ∈ K, spacelike y p) :
    (spatialGain Ω).test (N.alg V) :=
  (h.tests ho).some.test hl hc ho he hreserve

theorem LocallyApproximable.test_of_rim (h : LocallyApproximable N V) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (ho : IsOpen V) (he : Cyclic (N.alg V).commutant Ω)
    (hp : p ∈ closure V) (hs : ∀ y ∈ V, spacelike y p) :
    (spatialGain Ω).test (N.alg V) :=
  (h.tests ho).some.test_of_rim hl hc ho he hp hs

theorem LocallyApproximable.empty (h : LocallyApproximable N ∅) (Ω : H) :
    (spatialGain Ω).test (N.alg ∅) :=
  (h.tests isOpen_empty).some.empty Ω

end UniqueCFT.Entropy.Pulse
end
