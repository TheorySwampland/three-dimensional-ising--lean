module

public import UniqueCFT.Observation.Collision.Derivative
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Remove the separation cutoff only after the derivative estimate is
uniform. At a fixed mesh the sum of all label derivatives is in L². -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open MeasureTheory Filter UniqueCFT.Observation.Collision
open scoped Topology

variable {Y X : Type*} [MeasurableSpace Y] [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ} {M : ℝ}

theorem derivative_square (T : Terms Y X n) (hr : T.Regular ρ μ)
    (hs : ∀ᵐ x ∂locations μ n, ∀ᶠ ε : ℝ in 𝓝[>] 0, Separated ε x)
    (hb : ∀ ε : ℝ, 0 < ε → lpNorm (T.derivative ε) 2 (ρ.prod (locations μ n)) ≤ M) :
    (∫ y, ∫ x, (∑ i, T.v (x i) * T.D (y, x) i)^2 ∂locations μ n ∂ρ) ≤ M^2 := by
  let P := ρ.prod (locations μ n)
  let F := fun z : Y × (Fin n → X) => ∑ i, T.v (z.2 i) * T.D z i
  have hi : MemLp F 2 P := memLp_finsetSum Finset.univ (fun i _ => hr.derivative i)
  have hlim : Tendsto (fun ε => ∫ z, T.derivative ε z ^ 2 ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, F z ^ 2 ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => F z ^ 2)
      (.of_forall fun ε => (hr.derivative_memLp ε).integrable_sq.aestronglyMeasurable)
      (.of_forall fun ε => .of_forall fun z => ?_) hi.integrable_sq ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _), Terms.derivative]
      split
      · exact le_rfl
      · simpa using sq_nonneg (F z)
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz] with ε hε
      rw [Terms.derivative, ite_eq_left hε]
  rw [← integral_prod (fun z => F z ^ 2) hi.integrable_sq]
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he := hb ε hε
  rw [lpNorm_two_eq_sqrt (hr.derivative_memLp ε).aestronglyMeasurable] at he
  exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2)

end StressTensor.Affine.Posterior
end
