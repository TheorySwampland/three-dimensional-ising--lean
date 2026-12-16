module

public import UniqueCFT.Conformal.Domain.Slice

/-! Integrating the symmetry and locality pairings of the spatial
observables. In the locality pairing the bounded operator acts only
on a completed vector, with no domain condition on its image. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open MeasureTheory Filter Set GNS.Spectrum
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U} {A : ℝ → E → E}
    {N : VonNeumannAlgebra E}

private theorem integral_pair {x y : E} {F G : ℝ → E} (X : E →L[ℂ] E)
    (hf : Integrable F) (hg : Integrable G)
    (h : ∀ s, ⟪F s, X y⟫_ℂ = ⟪x, X (G s)⟫_ℂ) :
    ⟪∫ s, F s, X y⟫_ℂ = ⟪x, X (∫ s, G s)⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hf, ← integral_conj,
    ← X.integral_comp_comm hg, ← integral_inner (X.integrable_comp hg)]
  exact integral_congr_ae (Eventually.of_forall fun s => by simp only [inner_conj_symm, h])

private theorem cancel (U : OneParameterUnitaryGroup E) (s : ℝ) (x : E) :
    U.U s (U.U (-s) x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← U.add, add_neg_cancel, U.zero, one_apply_eq_self]

private theorem adjoint_orbit (U : OneParameterUnitaryGroup E) (s : ℝ) (x y : E) :
    ⟪U.U s x, y⟫_ℂ = ⟪x, U.U (-s) y⟫_ℂ := by
  rw [← inner_group U s x (U.U (-s) y), cancel]

/-- Weak locality of the sharp-time field with respect to a bounded
commutant operator translated back to the initial time. -/
def LocalSlices (S : Heat U) (A : ℝ → E → E) (N : VonNeumannAlgebra E) : Prop :=
  ∀ s : ℝ, ∀ X ∈ N.commutant, ∀ x ∈ core S, ∀ y ∈ core S,
    ⟪A s x, U.U (-s) (X (U.U s y))⟫_ℂ = ⟪x, U.U (-s) (X (U.U s (A s y)))⟫_ℂ

namespace Slice

variable (F : Slice hU A)

include F in
theorem symmetric_smear : Symmetric (groupHeat hU) (smear U A) := by
  intro x hx y hy
  apply integral_pair (ContinuousLinearMap.id ℂ E) (F.integrable hx) (F.integrable hy)
  intro s
  simp only [ContinuousLinearMap.id_apply, evolved]
  rw [adjoint_orbit, F.symmetric s _ (translate_core hx _) _ (translate_core hy _),
    adjoint_orbit, neg_neg]

include F in
theorem weakCommutation (h : LocalSlices (groupHeat hU) A N) :
    WeakCommutation (groupHeat hU) (smear U A) N := by
  intro X hX x hx y hy
  apply integral_pair X (F.integrable hx) (F.integrable hy)
  intro s
  have h₁ := h s X hX _ (translate_core hx (-s)) _ (translate_core hy (-s))
  rw [cancel, ← adjoint_orbit, ← adjoint_orbit, cancel] at h₁
  exact h₁

def seed (F : Slice hU A) : Seed hU (smear U A) where
  exponent := F.exponent
  constant := ∫ s, F.envelope s
  subcritical := F.subcritical
  nonneg := integral_nonneg F.estimate.nonneg
  symmetric := F.symmetric_smear
  bound t ht x := by
    rw [smear, evolved_heat _ _ ht.1]
    exact F.estimate.spacetime.bound t ht x

end Slice
end UniqueCFT.Diamond.Domain.Magnetic
end
