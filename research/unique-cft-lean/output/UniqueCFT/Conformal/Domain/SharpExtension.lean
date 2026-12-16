module

public import UniqueCFT.Conformal.Domain.SharpClosure

/-! Weak commutation on the positive heat range implies affiliation
of the closed field. No bounded commutant element is required to
preserve that range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open Filter Set GNS.Spectrum
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {S : Heat U} {A : E → E} {Ω : E}

def WeakCommutation (S : Heat U) (A : E → E) (N : VonNeumannAlgebra E) : Prop :=
  ∀ X ∈ N.commutant, ∀ x ∈ core S, ∀ y ∈ core S, ⟪A x, X y⟫_ℂ = ⟪x, X (A y)⟫_ℂ

theorem stable {N : VonNeumannAlgebra E} (hw : WeakCommutation S A N)
    {X : E →L[ℂ] E} (hx : X ∈ N.commutant) {x y : E}
    (hp : (x,y) ∈ closure (graph S A)) : (X x,X y) ∈ adjoint S A := by
  have hc : Continuous (fun q : E × E => (X q.1, X q.2)) :=
    (X.continuous.comp continuous_fst).prodMk (X.continuous.comp continuous_snd)
  apply closure_minimal _ ((closed_adjoint S A).preimage hc) hp
  rintro _ ⟨z, hz, rfl⟩ u hu
  exact hw X hx u hu z hz

theorem symmetric_pair {p q : E × E} (hp : p ∈ closure (graph S A)) (hq : q ∈ adjoint S A) :
    ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ := by
  have hc : IsClosed {z : E × E | ⟪z.1,q.2⟫_ℂ = ⟪z.2,q.1⟫_ℂ} :=
    isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  apply closure_minimal _ hc hp
  rintro _ ⟨z, hz, rfl⟩
  exact (hq z hz).symm

variable (hU : PositiveSpectrum U)
    (ha : Symmetric (groupHeat hU) A) (hc : SmallCommutator (groupHeat hU) A)

include ha hc

theorem symmetric_extension : ∀ x ∈ domain (groupHeat hU) A,
    ∀ y ∈ domain (groupHeat hU) A,
      ⟪x, extension (groupHeat hU) A y⟫_ℂ = ⟪extension (groupHeat hU) A x, y⟫_ℂ := by
  intro x hx y hy
  have hp := extension_mem hx
  rw [← close_adjoint hU ha hc] at hp
  exact symmetric_pair hp (extension_mem hy)

theorem affiliated {V : LocalAlgebra Ω} (hw : WeakCommutation (groupHeat hU) A V.algebra) :
    V.Affiliated (domain (groupHeat hU) A) (extension (groupHeat hU) A) := by
  intro X hx x h
  have hp := extension_mem h
  rw [← close_adjoint hU ha hc] at hp
  have hs := stable hw hx hp
  exact ⟨⟨_,hs⟩, extension_eq hU hs⟩

end UniqueCFT.Diamond.Domain.Magnetic
end
