module

public import UniqueCFT.Entropy.Inner.Reflection
public import UniqueCFT.Lattice.PlaneEntropy
import NonzeroQFT.EuclideanLatticeOrthogonal
import Mathlib.Tactic.FinCases

/-! Reflection symmetry of the zero-time plane entropy follows from
reflection of every spin moment in the critical free state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Inner QFTModel.Ising3D MeasureTheory Set
open scoped Real Topology

variable (ν : CriticalState)

theorem planeEmbed_horizontalFlip (x : PlaneSite) :
    planeEmbed (horizontalFlip x) = Function.update (planeEmbed x) 2 (-(planeEmbed x 2)) := by
  funext i
  fin_cases i <;> simp [planeEmbed, horizontalFlip]

theorem planeLaw_horizontalFlip : CylinderInvariant (planeLaw ν) horizontalFlip := by
  intro s x
  have hm : Measurable (fun ω : PlaneSite → Bool => ω ∘ horizontalFlip) :=
    Measurable.of_eval fun i => measurable_pi_apply (horizontalFlip i)
  rw [planeLaw_apply ν ((measurableSet_cylinder x).preimage hm),
    planeLaw_apply ν (measurableSet_cylinder x)]
  refine critical_cylinder_of_moments ν (fun i : ↥s => planeEmbed (horizontalFlip i.val))
    (fun i : ↥s => planeEmbed i.val) x ?_
  intro t
  let e := (Fintype.equivFin ↥t).symm
  have he (f : ↥s → ℝ) : (∏ i, f (e i)) = ∏ i ∈ t, f i :=
    (e.prod_comp (fun i => f i.val)).trans (Finset.prod_coe_sort t f)
  simp_rw [← he, planeEmbed_horizontalFlip]
  exact ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.tupleMoment_reflect
    ν (fun i => planeEmbed (e i).val.val) 2

theorem planeEntropy_horizontalFlip : FlipInvariant (planeEntropy ν) := by
  intro A
  rw [planeEntropy, planeDensity, (planeLaw_horizontalFlip ν).localState_reindex, entropy_reindex]
  rfl

end UniqueCFT
end
