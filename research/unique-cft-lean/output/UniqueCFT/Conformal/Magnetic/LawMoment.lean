module

public import UniqueCFT.Field.TestWindow
import UniqueCFT.Lattice.Even.Moment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Identification of the whole moment distribution on compact product
tests. The sampled spin correlations have a common local L² envelope.
This excludes a contact term on any coincidence diagonal, even for
repeated smearings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Sampling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ}

private theorem support_radius (f : Fin n → RealTest) (hc : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ R : ℝ, 0 < R ∧ ∀ i x, f i x ≠ 0 → ‖x‖ + 1 ≤ R := by
  have h : IsCompact (⋃ i, tsupport ⇑(f i)) := isCompact_iUnion fun i => hc i
  obtain ⟨r,hr⟩ := h.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1,by positivity,?_⟩
  intro i x hx
  have hm := mem_closedBall.mp (hr (Set.mem_iUnion.mpr ⟨i,subset_tsupport _ hx⟩))
  rw [dist_zero_right] at hm
  exact add_le_add_left (hm.trans (le_max_left _ _)) _

private theorem tendsto_kernel_product (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {R : ℝ} (hR : 0 < R)
    (P : ∀ j, Grid (a j)) (f : Fin n → RealTest) :
    Tendsto (fun j => ∫ x, productWeight f x *
      spinMomentDensity ν p (a j) ((P j).site ∘ x) ∂configurationVolume R n)
      atTop (𝓝 (∫ x, productWeight f x * K n x ∂configurationVolume R n)) := by
  obtain ⟨g,hg,hb⟩ := spinMomentDensity_majorant hμ hK hR n
  obtain ⟨B,hB⟩ := common_test_bound f
  have hp (x : Config 2 n) : |productWeight f x| ≤ |B|^n := by
    rw [productWeight,Finset.abs_prod,← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => (hB i _).trans (le_abs_self _))
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |B|^n * g x)
    (Eventually.of_forall fun j => ((continuous_productWeight f).measurable.mul
      (measurable_spinMomentDensity ν p (P j) n)).aestronglyMeasurable)
    ?_ ((hg.const_mul _).integrable (by norm_num)) ?_
  · filter_upwards [hb] with j hj
    filter_upwards [ae_configuration R n] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hp x) (hj (P j) x hx.1 hx.2) (abs_nonneg _) (by positivity)
  · filter_upwards [ae_distinct_coordinates R n] with x hx
    exact (tendsto_sampled_moment hμ hK P n x hx).const_mul (productWeight f x)

/-- No restriction is imposed on the intersections of the supports. -/
theorem mixedMoment_eq_kernel (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (f : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport ⇑(f i)) :
    mixedMoment μ f = ∫ x, productWeight f x * K n x := by
  obtain ⟨R,hR,hs⟩ := support_radius f hc
  let P := fun j => floorGrid (hμ.1.1 j)
  have he := tendsto_nhds_unique (tendsto_sample_product hμ hK hR (fun j _ => P j) f hc hs)
    (tendsto_kernel_product hμ hK hR P f)
  rw [he,configurationVolume,localVolume,← Measure.restrict_pi_pi]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  have ht := left_ne_zero_of_mul hn
  apply hx
  intro i _
  have hi : f i (x i) ≠ 0 := Finset.prod_ne_zero_iff.mp ht i (Finset.mem_univ _)
  rw [mem_closedBall,dist_zero_right]
  linarith only [hs i _ hi]

end UniqueCFT.Magnetic
end
