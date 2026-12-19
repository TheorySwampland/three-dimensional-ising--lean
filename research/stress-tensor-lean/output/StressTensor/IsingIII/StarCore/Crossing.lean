module

public import UniqueCFT.Analysis.Modular.Bisognano.Vector
public import UniqueCFT.Field.Spectrum.Gram

/-! A real core criterion for a total family of bounded crossing vectors.
Intersect a proposed closed real core with the given standard space.
The same strip functions have their lower and upper edges in the required
subspaces for this intersection. Uniqueness of the polar conjugation
on a complex total set forces equality of the two real spaces. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT.Modular UniqueCFT.Modular.Bisognano
open UniqueCFT.GNS.Spectrum.Wick ClosedSubmodule
open scoped ComplexConjugate InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E}

private theorem cyclic_of_total {U : ClosedSubmodule ℝ E}
    (ht : Total v) (hv : ∀ i, v i ∈ U) : U ⊔ U.mulI = ⊤ := by
  apply top_unique
  let W := U ⊔ U.mulI
  intro x _
  refine closure_minimal ?_ W.isClosed (ht x)
  intro y hy
  change y ∈ W
  suffices h : ∀ z : ℂ, z • y ∈ W by simpa only [one_smul] using h 1
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    intro z
    have hu : v i ∈ W := (le_sup_left : U ≤ W) (hv i)
    have hi : Complex.I • v i ∈ W := (le_sup_right : U.mulI ≤ W) (mulI_mem (hv i))
    rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    exact W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hi)
  | zero => intro z; rw [smul_zero]; exact W.zero_mem
  | add x y _ _ hx hy => intro z; rw [smul_add]; exact W.add_mem (hx z) (hy z)
  | smul b x _ hx => intro z; rw [← mul_smul]; exact hx _

private theorem symplectic_le {U V : ClosedSubmodule ℝ E} (h : U ≤ V) :
    V.symplComp ≤ U.symplComp := by
  intro x hx
  exact mem_symplComp_iff.mpr fun y hy => mem_symplComp_iff.mp hx y (h hy)

variable [CompleteSpace E]

/-- A complex total family whose full lower boundary lies in D
determines the real standard space inside D. -/
theorem crossing_core (S : StandardSubspace E) (D : ClosedSubmodule ℝ E)
    (ht : Total v) (F : ι → ℂ → E) (hF : ∀ i, Crossing S (F i))
    (h₀ : ∀ i, F i 0 = v i) (hD : ∀ i, ∀ t : ℝ, F i t ∈ D) :
    S.toClosedSubmodule ≤ D := by
  let U := S.toClosedSubmodule ⊓ D
  have hU : U ≤ S.toClosedSubmodule := inf_le_left
  have hi : U.mulI ≤ S.toClosedSubmodule.mulI := by
    rw [show U = _ from rfl, mulI_inf]
    exact inf_le_left
  have hu (i) (t : ℝ) : F i t ∈ U := ⟨(hF i).lower t, hD i t⟩
  let T : StandardSubspace E := {
    toClosedSubmodule := U
    IsSeparating := bot_unique ((inf_le_inf hU hi).trans S.IsSeparating.le)
    IsCyclic := cyclic_of_total ht (fun i => by simpa only [Complex.ofReal_zero, h₀] using hu i 0)
  }
  have hT (i) : Crossing T (F i) :=
    ⟨(hF i).hol, (hF i).cont, (hF i).bound, hu i,
      fun t => symplectic_le hU ((hF i).upper t)⟩
  have he (x : E) : polar T x = polar S x := by
    refine ht.induction (P := fun y => polar T y = polar S y)
      (isClosed_eq (polar T).continuous (polar S).continuous) (fun i => ?_)
      (by rw [map_zero, map_zero]) (fun _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun _ _ ha => by rw [map_smulₛₗ, map_smulₛₗ, ha]) x
    rw [← h₀, ← (hT i).reflection, ← (hF i).reflection]
  intro x hx
  have hx' : x ∈ T.toClosedSubmodule := polar_mem_iff.mp (by
    rw [he]
    exact symplectic_le hU (polar_mem hx))
  exact (show x ∈ U from hx').2

end StressTensor.IsingIII.StarCore
end
