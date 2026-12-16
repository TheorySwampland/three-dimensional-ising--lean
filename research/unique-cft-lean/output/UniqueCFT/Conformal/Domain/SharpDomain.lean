module

public import UniqueCFT.Conformal.Spectrum.Limit
public import UniqueCFT.Conformal.Domain.LocalAlgebra

/-! The adjoint of a field initially defined only on the positive
heat range. Closedness and uniqueness are proved directly for pairs,
without assigning any value to the operator off its domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set GNS.Spectrum
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E}

namespace Magnetic

variable (S : Heat U) (A : E → E)

/-- Vectors regularized for some strictly positive time. -/
def core : Set E := {x | ∃ t : ℝ, 0 < t ∧ ∃ y, S.T t y = x}

/-- Symmetry only on positive heat vectors. -/
def Symmetric : Prop := ∀ x ∈ core S, ∀ y ∈ core S, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ

def graph : Set (E × E) := (fun x => (x,A x)) '' core S

def adjoint : Set (E × E) :=
  {p | ∀ z ∈ core S, ⟪A z, p.1⟫_ℂ = ⟪z, p.2⟫_ℂ}

def domain : Set E := {x | ∃ y : E, (x,y) ∈ adjoint S A}

open scoped Classical in
def extension (x : E) := if h : ∃ y, (x,y) ∈ adjoint S A then h.choose else 0

theorem mem_core {t : ℝ} (ht : 0 < t) (x : E) : S.T t x ∈ core S :=
  ⟨t, ht, x, rfl⟩

theorem closed_adjoint : IsClosed (adjoint S A) := by
  refine isClosed_iff_clusterPt.mpr ?_
  intro p hp z hz
  have hc : IsClosed {q : E × E | ⟪A z, q.1⟫_ℂ = ⟪z, q.2⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  exact hc.closure_subset (closure_mono (show adjoint S A ⊆ _ from fun _ h => h z hz)
    (mem_closure_iff_clusterPt.mpr hp))

variable {S A}

theorem Symmetric.subset (h : Symmetric S A) : closure (graph S A) ⊆ adjoint S A := by
  refine closure_minimal ?_ (closed_adjoint S A)
  rintro _ ⟨x, hx, rfl⟩ z hz
  exact h z hz x hx

theorem extension_mem {x : E} (h : x ∈ domain S A) :
    (x, extension S A x) ∈ adjoint S A := by
  rw [extension, dite_eq_left (show ∃ y, (x,y) ∈ adjoint S A from h)]
  exact (show ∃ y, (x,y) ∈ adjoint S A from h).choose_spec

variable (hU : PositiveSpectrum U)

/-- Pairings on positive heat vectors separate arbitrary Hilbert vectors. -/
theorem ext {x y : E} (h : ∀ z ∈ core (groupHeat hU), ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  intro z
  apply tendsto_nhds_unique_of_eventuallyEq
    ((groupHeat_tendsto hU z).inner (𝕜 := ℂ) (tendsto_const_nhds (x := x)))
    ((groupHeat_tendsto hU z).inner (𝕜 := ℂ) (tendsto_const_nhds (x := y)))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact h _ (mem_core _ ht z)

theorem extension_eq {x y : E} (h : (x,y) ∈ adjoint (groupHeat hU) A) :
    extension (groupHeat hU) A x = y := by
  have he := extension_mem (show x ∈ domain (groupHeat hU) A from ⟨y,h⟩)
  exact ext hU fun z hz => (he z hz).symm.trans (h z hz)

theorem graph_extension :
    (fun x => (x, extension (groupHeat hU) A x)) '' domain (groupHeat hU) A =
      adjoint (groupHeat hU) A := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact extension_mem hx
  · rintro h
    exact ⟨p.1, ⟨p.2,h⟩, Prod.ext rfl (extension_eq hU h)⟩

theorem extension_core (ha : Symmetric (groupHeat hU) A)
    {x : E} (hx : x ∈ core (groupHeat hU)) :
    x ∈ domain (groupHeat hU) A ∧ extension (groupHeat hU) A x = A x := by
  have hp : (x,A x) ∈ adjoint (groupHeat hU) A := ha.subset (subset_closure ⟨_,hx,rfl⟩)
  exact ⟨⟨_,hp⟩, extension_eq hU hp⟩

end Magnetic
end UniqueCFT.Diamond.Domain
end
