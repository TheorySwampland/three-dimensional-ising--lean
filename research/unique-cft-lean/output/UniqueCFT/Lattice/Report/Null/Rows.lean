module

public import UniqueCFT.Lattice.Report.Null.RapidMap

/-! Real-coordinate continuity is stable under matrix operations,
including sums over the coordinate algebra and rapid pointwise
limits on closed subspaces of localized readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped Classical TensorProduct

variable {A E F G : Type} [CommRing A] [Algebra ℝ A]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {R S : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] F} {P : A ⊗[ℝ] F →ₗ[A] A ⊗[ℝ] G}

theorem continuous_baseChange (A : Type) [CommRing A] [Algebra ℝ A] [ContinuousSMul ℝ F]
    {L : E →ₗ[ℝ] F} (hL : Continuous L) : ContinuousRows (L.baseChange A) := by
  intro c l
  simp only [LinearMap.baseChange_tmul,coefficient_tmul]
  exact continuous_const.smul hL

namespace ContinuousRows

theorem add [ContinuousAdd F] (h : ContinuousRows R) (hs : ContinuousRows S) :
    ContinuousRows (R+S) := by
  intro c l
  simp only [LinearMap.add_apply,map_add]
  exact (h c l).add (hs c l)

theorem sub [ContinuousSub F] (h : ContinuousRows R) (hs : ContinuousRows S) :
    ContinuousRows (R-S) := by
  intro c l
  simp only [LinearMap.sub_apply,map_sub]
  exact (h c l).sub (hs c l)

theorem comp [FiniteDimensional ℝ A] [ContinuousAdd G]
    (hP : ContinuousRows P) (hR : ContinuousRows R) : ContinuousRows (P.comp R) := by
  intro c l
  let b := Module.finBasis ℝ A
  have he (x : E) : coefficient l ((P.comp R) (c ⊗ₜ[ℝ] x)) =
      ∑ i, coefficient l (P (b i ⊗ₜ[ℝ] coefficient (b.coord i) (R (c ⊗ₜ[ℝ] x)))) := by
    rw [←map_sum,←map_sum,reassemble,LinearMap.comp_apply]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (hP (b i) l).comp (hR c (b.coord i))

variable {Y : Type}

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

theorem of_tends [FiniteDimensional ℝ A] {N : Submodule ℝ ↥(localized Y)}
    (hN : IsClosed (N : Set ↥(localized Y)))
    (U : ℕ → (A ⊗[ℝ] ↥N →ₗ[A] A ⊗[ℝ] ↥(localized Y)))
    {L : A ⊗[ℝ] ↥N →ₗ[A] A ⊗[ℝ] ↥(localized Y)}
    (hU : ∀ n, ContinuousRows (E := ↥N) (H := ↥(localized Y)) (U n))
    (hL : ∀ x, ((localRapid Y).tensor A).Tends (fun n => U n x) (L x)) :
    ContinuousRows (E := ↥N) (H := ↥(localized Y)) L := by
  intro c l
  refine closed_limit N hN (fun n => entryMap (E := ↥N) (G := ↥(localized Y)) (U n) c l) _ (fun n => hU n c l) fun f => ?_
  refine rapid_tendsto ?_
  have hh := ((localRapid Y).tensor_iff A).mp
    (show (fun n => U n (c ⊗ₜ[ℝ] f) - L (c ⊗ₜ[ℝ] f)) ∈ ((localRapid Y).tensor A).sequences
      from hL _) l
  simp only [map_sub] at hh
  exact hh

end ContinuousRows
end UniqueCFT.Report.Null
end
