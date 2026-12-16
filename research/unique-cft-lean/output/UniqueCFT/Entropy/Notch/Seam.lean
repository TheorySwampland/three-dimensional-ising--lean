module

public import UniqueCFT.Entropy.Notch.Shape

/-! Two plane properties used in the notch argument. The slightly
larger region may be unbounded. The region being recovered is bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Notch

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {f : Profile} {O E : Set ℂ} {e : ℝ}

/-- Removal of the graph of each finite piecewise affine roof. -/
def Removable (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ {f : Profile}, Roof f → ∀ {U V W : Set ℂ}, IsOpen U → IsOpen V → IsOpen W →
    (∀ z ∈ U, z.im ≠ f z.re → z ∈ V ∪ W) → M U ≤ join (M V) (M W)

/-- Bounded-region duality with a positive collar, used before any
planar shape has been selected. -/
def Outer (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ {A B : Set ℂ}, Bornology.IsBounded A → IsOpen B → B.Nonempty →
    closure A ⊆ B → (M (closure A)ᶜ).commutant ≤ M B

theorem Removable.split (h : Removable M) (hf : Roof f) (ho : IsOpen O)
    (hp : O ⊆ above 0) : M O ≤ join (M (O ∩ upper f 0)) (M (opening f)) := by
  refine h hf ho (ho.inter (upper_open hf _)) (opening_open hf) ?_
  intro z hz hn
  rcases hn.lt_or_gt with h₁ | h₁
  · exact .inr ⟨hp hz,h₁⟩
  · exact .inl ⟨hz,show f z.re - 0 < z.im by rwa [sub_zero]⟩

theorem Removable.exterior (h : Removable M) (hf : Roof f) (hp : O ⊆ above 0) :
    M (closure (core O f))ᶜ ≤ join (M (closure O)ᶜ) (M (opening f)) := by
  refine h Roof.zero isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
    (opening_open hf) ?_
  exact cover_core hp f

theorem Outer.local (hd : Outer M) (h : Removable M) (hl : Sweep.PlanarLocal M)
    (hf : Roof f) (hp : O ⊆ above 0) (hb : Bornology.IsBounded O) (he : 0 < e) :
    cap (M O).commutant (M (opening f)) ≤ M (upper f e) := by
  have hs : M (closure O)ᶜ ≤ (M O).commutant :=
    hl.locality (disjoint_compl_left.mono_right subset_closure)
  have hc : Bornology.IsBounded (core O f) := hb.closure.subset inter_subset_left
  have hu : (upper f e).Nonempty :=
    ⟨⟨0,f 0+1⟩,show f 0 - e < f 0 + 1 by linarith⟩
  apply (anti ((h.exterior hf hp).trans (join_mono hs le_rfl))).trans
  apply hd hc (upper_open hf e) hu
  rw [(core_closed hf O).closure_eq]
  exact core_upper he O f

end UniqueCFT.Entropy.Notch
end
