module

public import UniqueCFT.Conformal.Domain.Common
public import UniqueCFT.Conformal.Domain.Field

/-! Passing from bounded operator localization to the generator-domain
conditions of the magnetic Ward argument. Each bounded region uses its
own von Neumann algebra, with the same vacuum vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set UniqueCFT.Modular Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Algebraic data of one standard local region and its modular action. -/
structure LocalAlgebra (Ω : E) where
  algebra : VonNeumannAlgebra E
  cyclic : Cyclic algebra Ω
  dual : Cyclic algebra.commutant Ω
  stable : ∀ t, conjugate (Modular.unitary (standard cyclic dual) t) algebra = algebra

namespace LocalAlgebra

variable {Ω : E} (N : LocalAlgebra Ω) {U : OneParameterUnitaryGroup E}

/-- The standard-space construction supplies the modular action,
its strong group law, and the spectral cutoff data. -/
def action : ModularAction E := localAction N.cyclic N.dual N.stable

theorem group : N.action.GroupLaw := (localResolution N.cyclic N.dual N.stable).group

theorem vacuum : N.action.Ω = Ω := rfl

/-- Affiliation is used only through invariance of the operator graph
under the bounded commutant. -/
def Affiliated (D : Set E) (A : E → E) : Prop :=
  ∀ T ∈ N.algebra.commutant, ∀ x ∈ D, T x ∈ D ∧ A (T x) = T (A x)

theorem commutes_of_affiliated {D : Set E} {A : E → E} (hv : Ω ∈ D)
    (ha : N.Affiliated D A) : N.action.Commutes A := by
  rintro _ ⟨T, ht, rfl⟩
  exact (ha T ht Ω hv).2

theorem symmetric_of_affiliated {D : Set E} {A : E → E} (hv : Ω ∈ D)
    (ha : N.Affiliated D A)
    (hs : ∀ x ∈ D, ∀ y ∈ D, ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ) :
    N.action.Symmetric A := by
  rintro _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩
  exact hs _ (ha X hx Ω hv).1 _ (ha Y hy Ω hv).1

/-- Bounded approximants supported in one local window. Their graph
components are not part of the hypothesis. -/
def LocalApprox (S : Heat U) (x : E) : Prop :=
  ∃ (W : Frame U) (G : Tube S 1) (f : ℝ → ℝ) (A : ℕ → E →L[ℂ] E),
    (∀ v, W.move 0 0 0 v = v) ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∫ s : ℝ, f s = 1) ∧
    Tendsto (fun j => A j Ω) atTop (𝓝 x) ∧
    (∃ B : ℝ, ∀ᶠ j in atTop, ‖star (A j) Ω‖ ≤ B) ∧
    UniformBox W G (vacuumPairs N.algebra Ω) (vacuumPairs N.algebra.commutant Ω)
      (fun j => A j Ω) (fun j => star (A j) Ω) f ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, SpacelikeBox W N.algebra Ω (A j) f h

theorem graph {S : Heat U} {x : E} (hv : ∀ t, U.U t Ω = Ω)
    (hx : SmoothVector U x) (ha : N.LocalApprox S x) :
    N.action.DifferentiableVector x ∧ N.action.GraphApprox (energy U) U.generatorDomain x := by
  obtain ⟨W, G, f, A, hw, hf, hc, hi, ht, hb, hl, hs⟩ := ha
  exact common_domain N.cyclic N.dual N.stable hv hw hf hc hi hx A ht hb hl hs

end LocalAlgebra
end UniqueCFT.Diamond.Domain
end
