module

public import UniqueCFT.Entropy.Kosaki.Moving

/-! A common Hilbert coupling supplies the comparison maps. Only the
limiting subspace must be approximable by the finite observations.
The ambient space itself need not be separable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)]
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The limiting state space and all observations are realized in G.
Recovery is only required on the image of the limiting space. -/
structure HilbertCoupling (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] (E G : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  observation : ∀ n, H n →ₗᵢ[ℝ] G
  limit : E →ₗᵢ[ℝ] G
  recover : ∀ a, ∃ u : ∀ n, H n, Tendsto (fun n => observation n (u n)) atTop (𝓝 (limit a))

namespace HilbertCoupling

variable (C : HilbertCoupling H E G)

def compare (n : ℕ) : E →L[ℝ] H n :=
  (adjoint (C.observation n).toContinuousLinearMap).comp C.limit.toContinuousLinearMap

private theorem adjoint_bound (n : ℕ) :
    ‖adjoint (C.observation n).toContinuousLinearMap‖ ≤ 1 := by
  rw [adjoint.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact ((C.observation n).norm_map v).le

theorem contractive (n : ℕ) : ‖C.compare n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  refine ((adjoint (C.observation n).toContinuousLinearMap).le_opNorm (C.limit a)).trans ?_
  rw [C.limit.norm_map]
  exact mul_le_mul_of_nonneg_right (C.adjoint_bound n) (norm_nonneg _)

private theorem adjoint_observation (n : ℕ) (u : H n) :
    adjoint (C.observation n).toContinuousLinearMap (C.observation n u) = u := by
  apply ext_inner_left ℝ
  intro v
  rw [adjoint_inner_right]
  exact (C.observation n).inner_map_map v u

/-- L² convergence on a common sample space implies strong approximation
for the contractive comparison maps. -/
theorem strong_of_tendsto {u : ∀ n, H n} {a : E}
    (hu : Tendsto (fun n => C.observation n (u n)) atTop (𝓝 (C.limit a))) :
    StrongApproximation C.compare u a := by
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  intro n
  let A := adjoint (C.observation n).toContinuousLinearMap
  have he : u n - C.compare n a = A (C.observation n (u n) - C.limit a) := by
    rw [map_sub]
    exact congrArg (· - C.compare n a) (C.adjoint_observation n (u n)).symm
  rw [he]
  exact (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (C.adjoint_bound n))

theorem tendsto_observation (a : E) :
    Tendsto (fun n => C.observation n (C.compare n a)) atTop (𝓝 (C.limit a)) := by
  obtain ⟨u, hu⟩ := C.recover a
  apply tendsto_of_tendsto_of_dist hu
  simp only [dist_eq_norm, ← map_sub, LinearIsometry.norm_map]
  exact C.strong_of_tendsto hu

theorem asymptotic_inner (a b : E) :
    Tendsto (fun n => ⟪C.compare n a, C.compare n b⟫) atTop (𝓝 ⟪a, b⟫) := by
  simpa only [LinearIsometry.inner_map_map] using
    (C.tendsto_observation a).inner (𝕜 := ℝ) (C.tendsto_observation b)

theorem strong_iff {u : ∀ n, H n} {a : E} :
    StrongApproximation C.compare u a ↔
      Tendsto (fun n => C.observation n (u n)) atTop (𝓝 (C.limit a)) := by
  refine ⟨fun h => ?_, C.strong_of_tendsto⟩
  apply tendsto_of_tendsto_of_dist (C.tendsto_observation a)
  simp only [dist_eq_norm, ← map_sub, LinearIsometry.norm_map, norm_sub_rev (C.compare _ a)]
  exact h

end HilbertCoupling
end UniqueCFT.Entropy.Kosaki
end
