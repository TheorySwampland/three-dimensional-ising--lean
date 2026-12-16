module

public import UniqueCFT.Lattice.TwoPoint.TestSum
import IsingI.Moments
import NonzeroQFT.JointMeasureRiemann

/-! For any separated continuum tuple, eventually there are lattice
samples on both sides of its kernel value, up to any given tolerance.
The upper and lower witnesses may be different. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation tendsto_joint_latticeRiemannSum)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel}

/-- Positive product tests localize the two sides of the kernel value to
any prescribed neighborhood of a distinct configuration, in every arity. -/
theorem separated_sample (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {n : ℕ} {x : Config 2 n} (hx : Function.Injective x)
    {U : Set (Config 2 n)} (hU : U ∈ 𝓝 x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      (∃ z : Fin n → Site, sampleTuple (a j) z ∈ U ∧
        spinMomentDensity ν p (a j) z < K n x + ε) ∧
      (∃ z : Fin n → Site, sampleTuple (a j) z ∈ U ∧
        K n x - ε < spinMomentDensity ν p (a j) z) := by
  obtain ⟨f, hp, hm, hc, hs, hclose⟩ := exists_product_test_near hK hx hU hε
  let w (j : ℕ) (z : Fin n → Site) := (a j) ^ (3 * n) * productWeight f (sampleTuple (a j) z)
  have hw : Tendsto (fun j => ∑' z, w j z) atTop (𝓝 1) := by
    have hriemann := tendsto_joint_latticeRiemannSum hμ.1 (continuous_productWeight f) hc
    rw [hm] at hriemann
    exact hriemann
  have hmom := ((IsingI.mixed_moments_converge ν p a μ hμ).1 n f).2.2
  have hhi := hmom.eventually_lt (hw.const_mul (K n x + ε))
    (by rw [mul_one]; linarith [(abs_lt.mp hclose).2])
  have hlo := (hw.const_mul (K n x - ε)).eventually_lt hmom
    (by rw [mul_one]; linarith [(abs_lt.mp hclose).1])
  filter_upwards [hhi, hlo] with j hj hj'
  obtain ⟨hws, hgs⟩ := lattice_product_sum ν p (hμ.1.1 j) f
  have hpos (z) : 0 ≤ w j z := mul_nonneg (pow_nonneg (hμ.1.1 j).le _) (hp _)
  have hnear {z} (hz : 0 < w j z) : sampleTuple (a j) z ∈ U :=
    hs (subset_tsupport _ fun he => hz.ne' (by simp only [w, he, mul_zero]))
  obtain ⟨z, hz, hlt⟩ := exists_lt_of_weighted_sum_lt hpos hws hgs hj
  obtain ⟨y, hy, hgt⟩ := exists_gt_of_lt_weighted_sum hpos hws hgs hj'
  exact ⟨⟨z, hnear hz, hlt⟩, ⟨y, hnear hy, hgt⟩⟩

private theorem lattice_point_sub (b : ℝ) (u v : Site) :
    latticePoint b (u - v) = latticePoint b u - latticePoint b v := by
  funext i
  simp only [latticePoint, Pi.sub_apply, Int.cast_sub, mul_sub]

/-- Near any nonzero displacement, the normalized two-spin correlations
eventually have a sample no higher, and a sample no lower, than the
limiting two-point kernel, allowing any fixed positive tolerance. -/
theorem two_point_sample (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {x : Point 2} (hx : x ≠ 0)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      (∃ y : Site, dist (latticePoint (a j) y) x < δ ∧
        spinCorrelation ν y / normalization ν p (a j) ^ 2 < K 2 ![0, x] + ε) ∧
      (∃ y : Site, dist (latticePoint (a j) y) x < δ ∧
        K 2 ![0, x] - ε < spinCorrelation ν y / normalization ν p (a j) ^ 2) := by
  have hi : Function.Injective ![(0 : Point 2), x] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let U := {q : Config 2 2 | dist (q 1 - q 0) x < δ}
  have hc : Continuous (fun q : Config 2 2 => q 1 - q 0) :=
    (continuous_apply 1).sub (continuous_apply 0)
  have hU : U ∈ 𝓝 ![(0 : Point 2), x] := by
    apply (isOpen_lt (hc.dist continuous_const) continuous_const).mem_nhds
    change dist (x - 0) x < δ
    rwa [sub_zero, dist_self]
  filter_upwards [separated_sample hμ hK hi hU hε] with j hj
  obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hj
  rw [spinMomentDensity_two] at hu' hv'
  refine ⟨⟨u 1 - u 0, ?_, hu'⟩, ⟨v 1 - v 0, ?_, hv'⟩⟩
  · rw [lattice_point_sub]
    exact hu
  · rw [lattice_point_sub]
    exact hv

end UniqueCFT
end
