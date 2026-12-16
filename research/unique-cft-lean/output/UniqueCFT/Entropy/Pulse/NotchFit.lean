module

public import UniqueCFT.Geometry.Pulse.NotchPatch
public import UniqueCFT.Entropy.Pulse.NotchCharge
public import UniqueCFT.Entropy.Pulse.Propagation

/-! The old graph suffices both for removing a planar opening and
for covering the enlarged exterior. On the old boundary only those
points where the rail actually changes require a planar seam test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {a L : ℝ} {i j : Rails a L}

structure LocalPatch (N : Net H) (Ω : H) (d : NotchPatch i j) : Prop where
  seam : N.alg d.patch ≤ N.alg (d.core ∪ d.hole)
  edge : ∀ x, j.g x ≠ i.g x →
    (0,x,i.g x) ∈ N.localRegion (N.alg (i.upper ∪ d.hole))
  rejoin : ∃ T, Apart T (N.alg d.hole) ∧ join T (N.alg d.hole) = (N.alg d.core).commutant
  test : (spatialGain Ω).test (N.alg d.hole)
  finite : chargeAt Ω (N.alg i.upper) (N.alg d.patch).commutant (N.alg d.hole) ≠ ⊤

namespace LocalPatch

variable {d : NotchPatch i j} (h : LocalPatch N Ω d)

include h

theorem patch_eq : Algebra.cap (N.alg d.core) (N.alg d.hole) = (N.alg d.patch).commutant := by
  rw [Algebra.cap,← alg_union _ d.core_open d.hole_open]
  exact congrArg VonNeumannAlgebra.commutant (le_antisymm
    (N.mono (union_subset (image_mono (develop_mono sdiff_subset)) d.hole_patch)) h.seam)

theorem split (hp : Propagates N) : N.alg i.capped ≤ N.alg (d.rest ∪ d.hole) := by
  let T := N.alg (d.rest ∪ d.hole)
  refine le_trans (hp d.slice _ _ i.open_capped (N.isOpen_localRegion T) ?_) (N.localRegion_le T)
  intro p hp' q hq hn
  rcases d.graph_contact hp' hq hn with ht | ht
  · exact ⟨_,d.rest_open,ht,N.mono subset_union_left⟩
  · exact ⟨_,d.patch_open,ht,h.seam.trans (N.mono (union_subset_union d.core_le Subset.rfl))⟩

theorem cover (hp : Propagates N) : N.alg j.upper ≤ join (N.alg i.upper) (N.alg d.hole) := by
  rw [← alg_union _ i.open_upper d.hole_open]
  let T := N.alg (i.upper ∪ d.hole)
  refine le_trans (hp d.slice _ _ j.open_upper (N.isOpen_localRegion T) ?_) (N.localRegion_le T)
  intro p hp' q hq hn
  rcases d.upper_contact hp' hq hn with ht | ht | ⟨x,hx,rfl⟩
  · exact ⟨_,i.open_upper,ht,N.mono subset_union_left⟩
  · exact ⟨_,d.hole_open,ht,N.mono subset_union_right⟩
  · exact h.edge x hx

def notch (hp : Propagates N) : Notch N Ω i j true where
  core := d.core
  hole := d.hole
  rest := d.rest
  core_open := d.core_open
  core_nonempty := d.core_nonempty
  hole_open := d.hole_open
  hole_nonempty := d.hole_nonempty
  rest_open := d.rest_open
  core_le := d.core_le
  hole_le := d.hole_le
  inside := d.rest_le
  separate := fun _ hp _ hq => d.separate hp hq
  split := h.split hp
  rejoin := h.rejoin
  test := h.test
  cover := h.cover hp
  finite := by rw [h.patch_eq]; exact h.finite

end LocalPatch
end UniqueCFT.Entropy.Pulse.Capped
end
