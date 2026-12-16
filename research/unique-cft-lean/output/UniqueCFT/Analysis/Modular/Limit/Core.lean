module

public import UniqueCFT.Analysis.Modular.Limit.Pair
public import UniqueCFT.Analysis.Modular.Limit.Projection
public import UniqueCFT.Analysis.Modular.Complement
import Mathlib.Tactic.Linarith

/-!
# Operator cores give convergence on the vacuum

The two-vector commutant argument passes the self-adjoint vacuum orbit
to its generated algebra without invoking bounded strong density.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter ClosedSubmodule Block
open scoped Topology InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : StarSubalgebra ℂ (E →L[ℂ] E)} {M : VonNeumannAlgebra E} {Ω : E}
    {K : ClosedSubmodule ℝ E}

private theorem star_inner_real (A : E →L[ℂ] E) (x y : E) :
    ⟪star A x, y⟫_ℝ = ⟪A y, x⟫_ℝ := by
  rw [real_inner_comm x (A y), inner_real_eq_re_inner, inner_real_eq_re_inner,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem CoreFor.local (h : CoreFor U M)
    (hk : ∀ A ∈ U, IsSelfAdjoint A → A Ω ∈ K) : localSpace M Ω ≤ K := by
  apply closure_minimal _ K.isClosed
  rintro _ ⟨A, hA, ha, rfl⟩
  change A Ω ∈ K
  rw [← orthogonal_orthogonal_eq K]
  apply (Kᗮ.mem_orthogonal' _).mpr
  intro ξ hξ
  let f (v : Pair E) := ⟪v.fst, ξ⟫_ℝ + ⟪v.snd, Ω⟫_ℝ
  have hf : Continuous f :=
    ((WithLp.continuous_fst 2 E E).inner continuous_const).add
      ((WithLp.continuous_snd 2 E E).inner continuous_const)
  have hz : f (pair (A Ω) (A ξ)) = 0 := by
    refine closure_minimal ?_ (isClosed_eq hf continuous_const) (two_vectors h hA Ω ξ)
    rintro _ ⟨B,hB,rfl⟩
    have hh := hk (B+star B) (add_mem hB (star_mem hB))
      (by rw [IsSelfAdjoint, star_add, star_star, add_comm])
    have hw := (K.mem_orthogonal _).mp hξ _ hh
    rw [add_apply, inner_add_left, star_inner_real] at hw
    exact hw
  change ⟪A Ω, ξ⟫_ℝ + ⟪A ξ, Ω⟫_ℝ = 0 at hz
  rw [← star_inner_real A Ω ξ, ha.star_eq] at hz
  linarith only [hz]

/-- The real subspace limit only demands approximation on self-adjoint
vacuum vectors of the chosen core. -/
theorem CoreFor.inner {N : ι → VonNeumannAlgebra E} {l : Filter ι}
    (h : CoreFor U M)
    (ha : ∀ A ∈ U, IsSelfAdjoint A → ∃ x : ι → E,
      Tendsto x l (𝓝 (A Ω)) ∧ ∀ᶠ i in l, x i ∈ localSpace (N i) Ω) :
    localSpace M Ω ≤ innerLimit (fun i => localSpace (N i) Ω) l := by
  apply h.local
  intro A hA hsa
  obtain ⟨x, hx, hm⟩ := ha A hA hsa
  exact innerLimit_of_tendsto hx hm

theorem algebra_motion_limit {N : ι → VonNeumannAlgebra E} {l : Filter ι}
    (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (k : ∀ i, Cyclic (N i) Ω) (k' : ∀ i, Cyclic (N i).commutant Ω)
    (hi : localSpace M Ω ≤ innerLimit (fun i => localSpace (N i) Ω) l)
    (ho : localSpace M.commutant Ω ≤ innerLimit (fun i => localSpace (N i).commutant Ω) l)
    (t : ℝ) (x : E) :
    Tendsto (fun i => motion (standard (k i) (k' i)) t x) l
      (𝓝 (motion (standard h h') t x)) := by
  simp only [localSpace_commutant h, fun i => localSpace_commutant (k i)] at ho
  exact (transform_limit (S := fun i => standard (k i) (k' i))
    (T := standard h h') hi ho).motion_limit t x

end UniqueCFT.Modular
end
