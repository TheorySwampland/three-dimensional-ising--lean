module

public import UniqueCFT.Analysis.Rigidity.Approx.Lift
public import UniqueCFT.Analysis.Rigidity.Approx.Recover
public import UniqueCFT.Analysis.Rigidity.Approx.Relabel
public import UniqueCFT.Analysis.Rigidity.Approx.Preserve

/-!
# Approximation in the complex convergent power series ring

First keep an arbitrary finite jet of a formal map into the common
zero set of finitely many convergent series. Including the source
coordinates among the variables and inverting their near-identity
map then gives approximation for equations with parameters.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

theorem artin (τ : Type) [Finite τ] : Approximation τ := by
  refine Approximation.of_option ?_ τ
  intro σ _ ih
  apply approximation_of_triangular
  intro δ _ n g j w ht N
  exact ht.lift ih N

theorem preserves (τ : Type) [Finite τ] :
    Arc.PreservesConstants (convergent τ).val.toRingHom :=
  Approximation.preserves (τ := τ) (@artin τ _)

end UniqueCFT.Rigidity.Approx
end
