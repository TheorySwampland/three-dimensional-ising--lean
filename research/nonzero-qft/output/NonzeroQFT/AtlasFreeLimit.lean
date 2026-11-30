module

public import NonzeroQFT.PublishedInfrared

/-! Identification of free-lattice limits from agreement on centered finite boxes. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- Every cofinal weak subsequence of the same embedded free boxes gives the
project's free boundary state. -/
theorem IsFreeBoundaryState.eq_of_subseq_freeBoxLaw {β : ℝ}
    {ν η : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hη : Tendsto (freeBoxLaw β ∘ φ) atTop (𝓝 η)) : η = ν :=
  tendsto_nhds_unique hη (hν.tendsto_freeBoxLaw.comp hφ.tendsto_atTop)

/-- The centered-cube supremum agrees with the spin product integrated against
any free boundary state at the same nonnegative inverse temperature. -/
theorem IsFreeBoundaryState.freeSpinProductMoment_eq_integral {β : ℝ} (hβ : 0 ≤ β)
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν) (s : Finset Site) :
    freeSpinProductMoment β s = ∫ σ, (∏ x ∈ s, spinValue σ x) ∂ν.toMeasure := by
  classical
  let obs (p : ↥s → Bool) : ℝ := ∏ x : ↥s, if p x then 1 else -1
  have hobs : (fun σ : SpinConfiguration => obs (fun i => σ i.val)) =
      fun σ => ∏ x ∈ s, spinValue σ x := by
    funext σ
    exact Finset.prod_coe_sort s (spinValue σ)
  have hlim := hν.tendsto_boxObservable s obs
  rw [hobs] at hlim
  refine tendsto_nhds_unique (tendsto_boxSpinProductMoment_atTop hβ s) (hlim.congr' ?_)
  filter_upwards [eventually_subset_box s] with r hr
  unfold boxSpinProductMoment
  congr 1
  funext σ
  rw [dite_eq_left hr]
  calc
    obs (fun i => σ ⟨i.val, hr i.property⟩) = ∏ i : ↥s, localSpin .free σ i.val := by
      unfold obs
      exact Finset.prod_congr rfl fun i _ => by simp [localSpin, hr i.property]
    _ = ∏ x ∈ s, localSpin .free σ x := Finset.prod_coe_sort s _

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
