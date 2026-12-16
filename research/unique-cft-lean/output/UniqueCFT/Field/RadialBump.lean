module

public import UniqueCFT.Field.TestWindow
public import NonzeroQFT.RegularityMoment
public import NonzeroQFT.RegularityBump
import NonzeroQFT.AngularDensityUniqueness

/-! Products of unit-mass bumps recover a separated kernel directly
from the joint moment representation at each distinct configuration.
No measurability of the arbitrary extension to collisions is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Metric Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (isOpen_setOf_injective_config unitBumpTest
   configBump_support configBump_nonneg
   configBump_mass configBump_hasCompactSupport unitBumpTest_eq_shiftProbe mollifiedMoment)
open scoped Topology

variable {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ} {x : Config 2 n}

/-- Unit-mass profiles with shrinking joint support recover each value of the
kernel. The profiles may depend on the radius and on the insertion label. -/
theorem tendsto_mixed_moment_of_shrinking_support
    (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x)
    {ι : Type*} {l : Filter ι} (f : ι → Fin n → RealTest)
    (hn : ∀ i y, 0 ≤ productWeight (f i) y)
    (hm : ∀ i, (∫ y, productWeight (f i) y) = 1)
    (hc : ∀ i, HasCompactSupport (productWeight (f i)))
    (hs : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, tsupport (productWeight (f i)) ⊆ U) :
    Tendsto (fun i => mixedMoment μ (f i)) l (𝓝 (K n x)) := by
  have hd := (isOpen_setOf_injective_config 2 n).mem_nhds hx
  have hcont : ContinuousAt (K n) x := by
    obtain ⟨_, _, hk⟩ := hK
    exact (hk n).1.continuousOn.continuousAt hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear := Metric.tendsto_nhds.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [hs _ (inter_mem hd hnear)] with i hi
  let P := productWeight (f i)
  have hP : Integrable P volume :=
    (continuous_productWeight _).integrable_of_hasCompactSupport (hc i)
  obtain ⟨hint, heq⟩ := productWeight_integral hK (f i) (hc i) (fun _ hy => (hi hy).1)
  have hdiff : (∫ y, (K n y - K n x) * P y) = mixedMoment μ (f i) - K n x := by
    simp_rw [sub_mul]
    rw [integral_sub hint (hP.const_mul _), integral_const_mul, heq, hm, mul_one]
  have hbound (y) : ‖(K n y - K n x) * P y‖ ≤ ε / 2 * P y := by
    by_cases hy : P y = 0
    · simp [hy]
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ P y from hn i y)]
    apply mul_le_mul_of_nonneg_right _ (hn i y)
    rw [← dist_eq_norm]
    exact (hi (subset_tsupport _ hy)).2.le
  have hv := norm_integral_le_of_norm_le (hP.const_mul (ε / 2)) (Eventually.of_forall hbound)
  rw [hdiff, integral_const_mul, hm, mul_one] at hv
  rw [dist_eq_norm]
  exact hv.trans_lt (half_lt_self hε)

/-- Each separated point value is the limit of positive normalized product
smearings with a common radius approaching zero. -/
theorem tendsto_mixed_moment_unit_bump (hK : RepresentsSeparatedMoments μ K)
    (hx : Function.Injective x) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      mixedMoment μ (fun i => unitBumpTest (x i) r r.2)) atBot (𝓝 (K n x)) := by
  refine tendsto_mixed_moment_of_shrinking_support hK hx
    (fun (r : Set.Ioi (0 : ℝ)) i => unitBumpTest (x i) r r.2)
    (fun r => configBump_nonneg x r r.2) (fun r => configBump_mass x r r.2)
    (fun r => configBump_hasCompactSupport x r r.2) ?_
  intro U hU
  obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.mp hU
  filter_upwards [eventually_le_atBot (⟨δ, hδ⟩ : Set.Ioi (0 : ℝ))] with r hr
  exact (closure_minimal (configBump_support x r r.2) isClosed_closedBall).trans
    ((closedBall_subset_closedBall hr).trans hb)

/-- Equivalent expression using the translated origin bump of Ising I. -/
theorem tendsto_mollified_moment (hK : RepresentsSeparatedMoments μ K)
    (hx : Function.Injective x) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => mollifiedMoment μ x r r.2) atBot (𝓝 (K n x)) := by
  simp only [mollifiedMoment, ← unitBumpTest_eq_shiftProbe]
  exact tendsto_mixed_moment_unit_bump hK hx

end UniqueCFT
end
