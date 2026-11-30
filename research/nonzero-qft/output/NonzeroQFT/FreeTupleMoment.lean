module

public import NonzeroQFT.FreeObservable
public import NonzeroQFT.FreeState

/-! Local convergence of the spin products tested on arbitrary ordered site tuples. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter
open scoped Topology

/-- Repeated-site moments at thermodynamic equilibrium are limits of their
finite free-box counterparts, using only convergence on cylinders. -/
theorem IsFreeBoundaryState.tendsto_boxTupleMoment {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    {n : ℕ} (z : Fin n → Site) :
    Tendsto (fun r => boxExpectation r β .free (fun σ => ∏ i, localSpin .free σ (z i))) atTop
      (𝓝 (∫ σ, ∏ i, spinValue σ (z i) ∂ν.toMeasure)) := by
  classical
  let s : Finset Site := Finset.univ.image z
  let lift (i : Fin n) : s := ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
  let F (v : s → Bool) : ℝ := ∏ i, if v (lift i) then 1 else -1
  have h := hν.tendsto_boxObservable s F
  apply h.congr'
  filter_upwards [eventually_subset_box s] with r hr
  congr 1
  funext σ
  simp only [dite_eq_left hr, F]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : z i ∈ box r := hr (lift i).property
  simp [localSpin, hi, lift]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
