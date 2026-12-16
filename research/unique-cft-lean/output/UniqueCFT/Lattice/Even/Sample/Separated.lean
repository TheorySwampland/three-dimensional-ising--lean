module

public import UniqueCFT.Lattice.Even.Sample.Moment
import Mathlib.Tactic.Linarith

/-!
# All-even witnesses near any separated configuration

The kernel value can be approached from either side on each sufficiently
fine mesh. The witnesses may be different. Requiring every site coordinate
to be even is compatible with the site reflections used for finite
differences on the lattice.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Sampling

open MeasureTheory Filter Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

private lemma weighted_witnesses {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    (w g : Ω → ℝ) (hw : ∀ y, 0 ≤ w y) (hi : Integrable w ρ) (hm : (∫ y, w y ∂ρ) = 1)
    (hg : Integrable (fun y => w y * g y) ρ) {L H : ℝ}
    (hl : L < ∫ y, w y * g y ∂ρ) (hh : (∫ y, w y * g y ∂ρ) < H) :
    (∃ y, 0 < w y ∧ g y < H) ∧ (∃ y, 0 < w y ∧ L < g y) := by
  constructor
  · by_contra! h
    have he : (∫ y, w y * H ∂ρ) ≤ ∫ y, w y * g y ∂ρ := by
      refine integral_mono (hi.mul_const H) hg fun y => ?_
      rcases (hw y).eq_or_lt with hy | hy
      · simp [← hy]
      · exact mul_le_mul_of_nonneg_left (h y hy) hy.le
    rw [integral_mul_const, hm, one_mul] at he
    exact hh.not_ge he
  · by_contra! h
    have he : (∫ y, w y * g y ∂ρ) ≤ ∫ y, w y * L ∂ρ := by
      refine integral_mono hg (hi.mul_const L) fun y => ?_
      rcases (hw y).eq_or_lt with hy | hy
      · simp [← hy]
      · exact mul_le_mul_of_nonneg_left (h y hy) hy.le
    rw [integral_mul_const, hm, one_mul] at he
    exact hl.not_ge he

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
  {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ}

/-- Each insertion is sampled by its own grid, uniformly close to the
identity in physical coordinates. -/
theorem separated_sample_grid (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (P : ∀ j, Fin n → Grid (mesh j))
    {x : Config 2 n} (hx : Function.Injective x) {U : Set (Config 2 n)} (hU : U ∈ 𝓝 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      (∃ y : Config 2 n, sampleTuple (mesh j) (fun i => (P j i).site (y i)) ∈ U ∧
        spinMomentDensity ν p (mesh j) (fun i => (P j i).site (y i)) < K n x + ε) ∧
      (∃ y : Config 2 n, sampleTuple (mesh j) (fun i => (P j i).site (y i)) ∈ U ∧
        K n x - ε < spinMomentDensity ν p (mesh j) (fun i => (P j i).site (y i))) := by
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨f, hp, hm, hc, hs, hclose⟩ :=
    exists_product_test_near hK hx (ball_mem_nhds x (half_pos hδ)) hε
  obtain ⟨R, hR, hcf, hsf⟩ := productWindow hc hm
  have hweight := (productWeight_local_mass hsf).trans hm
  have ht := tendsto_sample_product hμ hK hR P f hcf hsf
  have hlo : K n x - ε < mixedMoment μ f := by linarith only [(abs_lt.mp hclose).1]
  have hhi : mixedMoment μ f < K n x + ε := by linarith only [(abs_lt.mp hclose).2]
  obtain ⟨B, hb⟩ := common_test_bound f
  filter_upwards [ht.eventually_const_lt hlo, ht.eventually_lt_const hhi,
    hμ.1.2.eventually_le_const (half_pos hδ)] with j hj hj' ha
  let z := fun y : Config 2 n => fun i => (P j i).site (y i)
  have hi := integrable_readout_density ν p (P j) R (fun i => f i)
    (fun i => (f i).continuous.measurable) hb
  have hmem (y : Config 2 n) (hy : 0 < productWeight f y) : sampleTuple (mesh j) (z y) ∈ U := by
    have hyx := mem_ball.mp (hs (subset_tsupport _ (Function.mem_support.mpr hy.ne')))
    have hd : dist (sampleTuple (mesh j) (z y)) y ≤ mesh j := by
      rw [dist_eq_norm]
      exact (pi_norm_le_iff_of_nonneg (hμ.1.1 j).le).mpr fun i => (P j i).close (y i)
    apply hu
    rw [mem_ball]
    exact (dist_triangle _ y _).trans_lt (by linarith only [hyx, hd, ha])
  obtain ⟨⟨y, hy, hy'⟩, ⟨v, hv, hv'⟩⟩ := weighted_witnesses (productWeight f)
    (fun y => spinMomentDensity ν p (mesh j) (z y)) hp (integrable_productWeight f R)
    hweight hi hj hj'
  exact ⟨⟨y, hmem y hy, hy'⟩, ⟨v, hmem v hv, hv'⟩⟩

/-- For reciprocal integral meshes the two witnesses can be required
to lie entirely in the all-even sublattice. No further subsequence or
dilation covariance of the limit is needed. -/
theorem separated_sample_even {m : ℕ → ℕ} (hm : ∀ j, 0 < m j)
    (hμ : IsSubsequentialScalingLimit ν p (fun j => (m j : ℝ)⁻¹) μ)
    (hK : RepresentsSeparatedMoments μ K) {x : Config 2 n} (hx : Function.Injective x)
    {U : Set (Config 2 n)} (hU : U ∈ 𝓝 x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      (∃ z : Fin n → Site, (∀ i d, Even (z i d)) ∧ sampleTuple (m j : ℝ)⁻¹ z ∈ U ∧
        spinMomentDensity ν p (m j : ℝ)⁻¹ z < K n x + ε) ∧
      (∃ z : Fin n → Site, (∀ i d, Even (z i d)) ∧ sampleTuple (m j : ℝ)⁻¹ z ∈ U ∧
        K n x - ε < spinMomentDensity ν p (m j : ℝ)⁻¹ z) := by
  filter_upwards [separated_sample_grid hμ hK (fun j _ => evenGrid (hm j)) hx hU hε]
    with j hj
  obtain ⟨⟨y, hy⟩, ⟨v, hv⟩⟩ := hj
  exact ⟨⟨fun i => (evenGrid (hm j)).site (y i), fun i => evenGrid_even (hm j) (y i), hy⟩,
    ⟨fun i => (evenGrid (hm j)).site (v i), fun i => evenGrid_even (hm j) (v i), hv⟩⟩

end UniqueCFT.Sampling

end
