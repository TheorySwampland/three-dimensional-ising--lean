module

public import StressTensor.Ward.Polynomial
public import UniqueCFT.Observation.MaskReadout

/-! A Wick polynomial can be moved to a larger detector by embedding
all magnetic legs. Every instrumental contraction is preserved. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open UniqueCFT.Observation
open StressTensor.Ward (polynomial polynomial_step polynomial_empty)

variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] [DecidableEq ι]

theorem polynomial_read (U : E →ₗᵢ[ℝ] H) (q : ι → E) (J : Finset ι) (y : H) :
    polynomial q J (readProjection U y) = polynomial (U ∘ q) J y := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with h | h
    · subst J
      rw [polynomial_empty,polynomial_empty]
    have hs := Finset.erase_ssubset h.choose_spec
    simp only [polynomial_step q h, polynomial_step (U ∘ q) h, readProjection_inner_right, ih _ hs]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset j _) hs)]
    simp only [Function.comp_apply, LinearIsometry.inner_map_map]

end StressTensor.Local.Remote
end
