module

public import UniqueCFT.Conformal.Spectrum.Completion
import Mathlib.Topology.Compactness.LocallyCompact

/-! Local generation promotes pointwise separation to locality. A finite
subcover is used on one side at a time, so the separating wedges may
depend on both points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge Entropy.PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {p : Point} {K : Set Point}

def PairwiseLocal (N : Net H) : Prop :=
  ∀ p q, spacelike p q → ∃ S U : Set Point, IsOpen S ∧ IsOpen U ∧ p ∈ S ∧ q ∈ U ∧
    Apart (N.alg S) (N.alg U)

theorem PairwiseLocal.compact (hl : PairwiseLocal N) (hc : IsCompact K)
    (hs : ∀ q ∈ K, spacelike p q) :
    ∃ S, IsOpen S ∧ p ∈ S ∧ ∀ q ∈ K, ∃ U, IsOpen U ∧ q ∈ U ∧ Apart (N.alg S) (N.alg U) := by
  refine hc.induction_on (p := fun T => ∃ S, IsOpen S ∧ p ∈ S ∧ ∀ q ∈ T,
    ∃ U, IsOpen U ∧ q ∈ U ∧ Apart (N.alg S) (N.alg U)) ?_ ?_ ?_ ?_
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ hm => hm.elim⟩
  · rintro _ _ ht ⟨S,ho,hp,h⟩
    exact ⟨S,ho,hp,fun q hq => h q (ht hq)⟩
  · rintro _ _ ⟨S,ho,hp,h⟩ ⟨T,ho',hp',h'⟩
    refine ⟨S ∩ T,ho.inter ho',⟨hp,hp'⟩,fun q hq => ?_⟩
    rcases hq with hq | hq
    · obtain ⟨U,hu,hm,ha⟩ := h q hq
      exact ⟨U,hu,hm,ha.mono (N.mono inter_subset_left) le_rfl⟩
    · obtain ⟨U,hu,hm,ha⟩ := h' q hq
      exact ⟨U,hu,hm,ha.mono (N.mono inter_subset_right) le_rfl⟩
  · intro q hq
    obtain ⟨S,U,ho,hu,hp,hm,ha⟩ := hl p q (hs q hq)
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hm),S,ho,hp,
      fun _ hy => ⟨U,hu,hy,ha⟩⟩

theorem PairwiseLocal.local (hl : PairwiseLocal N) : Local N.alg := by
  intro S U ho hu hs
  apply N.generate _ _ hu
  intro q hq
  obtain ⟨K,hc,hk,hsub⟩ := exists_compact_subset hu hq
  refine ⟨interior K,isOpen_interior,hk,Apart.symm ?_⟩
  apply N.generate _ _ ho
  intro p hp
  obtain ⟨T,ht,hm,hd⟩ := hl.compact hc (fun x hx => hs p hp x (hsub hx))
  refine ⟨T,ht,hm,Apart.symm ?_⟩
  apply N.generate _ _ isOpen_interior
  intro x hx
  obtain ⟨V,hv,hy,ha⟩ := hd x (interior_subset hx)
  exact ⟨V,hv,hy,ha.symm⟩

def Separates (N : Net H) : Prop :=
  ∀ p q, spacelike p q → ∃ S U : Set Point, IsOpen S ∧ IsOpen U ∧ p ∈ S ∧ q ∈ U ∧
    (∀ x ∈ S, ∀ y ∈ U, spacelike x y) ∧ (N.alg U).commutant = N.alg S

theorem locality (h : Local N.alg) (hd : Separates N) : Local (net N).alg := by
  apply PairwiseLocal.local
  intro p q hs
  obtain ⟨S,U,ho,hu,hp,hq,hsp,he⟩ := hd p q hs
  refine ⟨S,U,ho,hu,hp,hq,Apart.symm ?_⟩
  rw [eq_of_duality h ho hu hsp he]
  exact net_relative N U S hu ho (fun x hx y hy => spacelike_swap (hsp y hy x hx))

end UniqueCFT.GNS.Spectrum.Completion
end
