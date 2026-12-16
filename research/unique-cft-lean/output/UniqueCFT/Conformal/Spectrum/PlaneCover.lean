module

public import UniqueCFT.Conformal.Spectrum.Horizontal

/-! Pointwise open tests suffice to prove spacelike commutation of a
plane net with a spacetime net. Only one relatively compact spacetime
window is needed at a time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge Geometry.Pulse Entropy.PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set ℂ → VonNeumannAlgebra H} {N : Net H}

def PlanePair (N : Net H) (P : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ z q, spacelike (plane z) q → ∃ A U, IsOpen A ∧ IsOpen U ∧ z ∈ A ∧ q ∈ U ∧
    Apart (P A) (N.alg U)

theorem PlanePair.compact (hl : PlanePair N P) (h : Generated P) {z : ℂ} {K : Set Point}
    (hc : IsCompact K) (hs : ∀ q ∈ K, spacelike (plane z) q) :
    ∃ A, IsOpen A ∧ z ∈ A ∧ ∀ q ∈ K, ∃ U, IsOpen U ∧ q ∈ U ∧ Apart (P A) (N.alg U) := by
  refine hc.induction_on (p := fun T => ∃ A, IsOpen A ∧ z ∈ A ∧ ∀ q ∈ T,
    ∃ U, IsOpen U ∧ q ∈ U ∧ Apart (P A) (N.alg U)) ?_ ?_ ?_ ?_
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ hm => hm.elim⟩
  · rintro _ _ ht ⟨A,ho,hz,he⟩
    exact ⟨A,ho,hz,fun q hq => he q (ht hq)⟩
  · rintro _ _ ⟨A,ho,hz,he⟩ ⟨B,ho',hz',he'⟩
    refine ⟨A ∩ B,ho.inter ho',⟨hz,hz'⟩,fun q hq => ?_⟩
    rcases hq with hq | hq
    · obtain ⟨U,hu,hm,ha⟩ := he q hq
      exact ⟨U,hu,hm,ha.mono (h.mono inter_subset_left) le_rfl⟩
    · obtain ⟨U,hu,hm,ha⟩ := he' q hq
      exact ⟨U,hu,hm,ha.mono (h.mono inter_subset_right) le_rfl⟩
  · intro q hq
    obtain ⟨A,U,ho,hu,hz,hm,ha⟩ := hl z q (hs q hq)
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hm),A,ho,hz,
      fun _ hy => ⟨U,hu,hy,ha⟩⟩

theorem PlanePair.local (hl : PlanePair N P) (h : Generated P) : PlaneLocal N P := by
  intro A U ho hu hs
  apply Apart.symm
  apply N.generate _ _ hu
  intro q hq
  obtain ⟨K,hc,hk,hsub⟩ := exists_compact_subset hu hq
  refine ⟨interior K,isOpen_interior,hk,Apart.symm ?_⟩
  apply h.generate _ _ ho
  intro z hz
  obtain ⟨B,ht,hm,hd⟩ := hl.compact h hc (fun x hx => hs z hz x (hsub hx))
  refine ⟨B,ht,hm,Apart.symm ?_⟩
  apply N.generate _ _ isOpen_interior
  intro x hx
  obtain ⟨V,hv,hy,ha⟩ := hd x (interior_subset hx)
  exact ⟨V,hv,hy,ha.symm⟩

end UniqueCFT.GNS.Spectrum.Completion
end
