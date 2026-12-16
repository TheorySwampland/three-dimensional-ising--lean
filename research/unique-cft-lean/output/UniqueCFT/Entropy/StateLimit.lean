module

public import UniqueCFT.Entropy.State

/-!
# Infinite-volume square-root state

Entrywise convergence uses the full directed set of finite exterior regions.
The limit is independent of the shape of any cofinal exhaustion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Filter MeasureTheory Matrix
open scoped Topology

variable {ι : Type*} [DecidableEq ι] {s t u v : Finset ι}
variable (ν : ProbabilityMeasure (ι → Bool))

theorem reduction_split (hd : Disjoint t u) (hv : t ∪ u = v) (x y : Pattern s) :
    reduction ν s v x y = ∑ z : Pattern t, ∑ w : Pattern u,
      Real.sqrt (ν.toMeasure.real ((cylinder x ∩ cylinder z) ∩ cylinder w)) *
      Real.sqrt (ν.toMeasure.real ((cylinder y ∩ cylinder z) ∩ cylinder w)) := by
  rw [reduction_apply, ← Equiv.sum_comp (split hd hv).symm, Fintype.sum_prod_type]
  simp only [cylinder_split_symm, Set.inter_assoc]

/-- Refining exterior information can only reduce the overlap of the
two square-root probability vectors. -/
theorem reduction_antitone (x y : Pattern s) :
    Antitone (fun t => reduction ν s t x y) := by
  intro t u h
  change reduction ν s u x y ≤ reduction ν s t x y
  rw [reduction_split ν disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h),
    reduction_apply]
  refine Finset.sum_le_sum fun z _ => ?_
  have hx := sum_inter_cylinder ν (u \ t)
    ((measurableSet_cylinder x).inter (measurableSet_cylinder z))
  have hy := sum_inter_cylinder ν (u \ t)
    ((measurableSet_cylinder y).inter (measurableSet_cylinder z))
  rw [← hx, ← hy]
  exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)

/-- Canonical local density on an arbitrary finite region. Each finite
exterior approximant is obtained from a genuine pure square-root vector. -/
def localState (s : Finset ι) : Matrix (Pattern s) (Pattern s) ℝ :=
  Matrix.of fun x y => ⨅ t : Finset ι, reduction ν s (t \ s) x y

theorem tendsto_reduction_apply (x y : Pattern s) :
    Tendsto (fun t => reduction ν s (t \ s) x y) atTop (𝓝 (localState ν s x y)) := by
  refine tendsto_atTop_ciInf ?_ ?_
  · intro t u h
    exact reduction_antitone ν x y (sdiff_le_sdiff_right h)
  · exact ⟨0, by rintro _ ⟨t, rfl⟩; exact reduction_nonneg ν _ x y⟩

theorem tendsto_reduction (s : Finset ι) :
    Tendsto (fun t => reduction ν s (t \ s)) atTop (𝓝 (localState ν s)) :=
  tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => tendsto_reduction_apply ν x y

theorem localState_nonneg (x y : Pattern s) : 0 ≤ localState ν s x y :=
  ge_of_tendsto (tendsto_reduction_apply ν x y) (Eventually.of_forall fun _ =>
    reduction_nonneg ν _ x y)

theorem localState_posSemidef (s : Finset ι) : (localState ν s).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto (tendsto_reduction ν s)
    (Eventually.of_forall fun _ => reduction_posSemidef ν _ _)

/-- The diagonal retains exactly the original distribution on this region. -/
theorem localState_diag (x : Pattern s) :
    localState ν s x x = ν.toMeasure.real (cylinder x) := by
  apply tendsto_nhds_unique (tendsto_reduction_apply ν x x)
  simp only [reduction_diag]
  exact tendsto_const_nhds

theorem localState_trace (s : Finset ι) : (localState ν s).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, localState_diag]
  simpa using sum_inter_cylinder ν s MeasurableSet.univ

end UniqueCFT.Entropy
end
