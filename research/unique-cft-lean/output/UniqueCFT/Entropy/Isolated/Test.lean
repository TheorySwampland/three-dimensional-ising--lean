module

public import UniqueCFT.Entropy.Contact.Interior
import Mathlib.Topology.Connected.Clopen

/-! The right-hand testing arm can be any bounded open window of the
plane. At each compact stage the unused open collar is cyclic. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : Set ℂ → VonNeumannAlgebra H}
    {Ω : H} {r : ℝ} {A : Set ℂ}

theorem PlanarLocal.spatial_test (h : PlanarLocal M) (hs : CircleCover M r)
    (hc : ∀ U : Set ℂ, IsOpen U → U.Nonempty → Cyclic (M U) Ω)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) :
    (spatialGain Ω).test (M A) := by
  obtain ⟨p,hp⟩ := exists_probe_exhaustion ho
  obtain ⟨S,hS,hm⟩ := hp.matrices h hs ho hb
  rcases A.eq_empty_or_nonempty with he | hn
  · subst A
    have ht : M ∅ = S 0 := le_antisymm
      (hs ∅ isOpen_empty (by simp) 0 (S 0) fun _ hz => False.elim hz.1) (hm.subset _)
    exact Or.inl (ht.symm ▸ hm.factor 0)
  have hn' : (closure A)ᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp (by simpa using hb.isCompact_closure.ne_univ)
  have hx : Cyclic (M A).commutant Ω :=
    (hc _ isClosed_closure.isOpen_compl hn').mono (h.locality
      (disjoint_compl_left.mono_right subset_closure))
  refine Or.inr ⟨⟨S,hm,hx,fun n => ?_⟩⟩
  let B := probeBase (p n)
  have ht : (A \ closure B).Nonempty := by
    refine sdiff_nonempty.mpr (fun he => ?_)
    have hcl : IsClosed A := (le_antisymm he (hp.inside n) : A = closure B).symm ▸ isClosed_closure
    exact hb.isCompact_closure.ne_univ (hcl.closure_eq.trans (IsClopen.eq_univ ⟨hcl,ho⟩ hn))
  exact ⟨M (A \ closure B),h.isotone sdiff_subset,
    (h.locality (show Disjoint (A \ closure B) B from
      disjoint_left.mpr fun _ hu hv => hu.2 (subset_closure hv))).mono le_rfl (hS n),
    hc _ (ho.sdiff isClosed_closure) ht⟩

end UniqueCFT.Entropy.Sweep
end
