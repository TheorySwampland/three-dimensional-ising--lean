module

public import NonzeroQFT.BalancedContactWitness
public import NonzeroQFT.HermiteCompactness
import NonzeroQFT.AtlasUpperCubeGeometry
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio

/-! A positive reflected pairing on every convergent sequence of reciprocal integer meshes. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter OsterwalderSchraderAxiom
open scoped Topology

/-- Summing the pointwise lower bound on the outer half of the cube gives
a uniform positive fraction of its susceptibility at every positive scale. -/
theorem CriticalState.exists_uniform_half_susceptibility_ratio (ν : CriticalState) :
    ∃ q : ℝ, q < 1 ∧ ∀ N : ℕ, 0 < N →
      boxSusceptibility ν (N / 2) / boxSusceptibility ν N ≤ q := by
  obtain ⟨K, hK, hlo⟩ :=
    ν.hasEnergyBound.exists_susceptibility_le_spinCorrelation ν.selectionMMS
  refine ⟨1 - K⁻¹, sub_lt_self _ (inv_pos.mpr hK), ?_⟩
  intro N hN
  have hχ := ν.boxSusceptibility_pos N
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub : box (N / 2) ⊆ box N := fun _ hx =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans (by omega))
  have hcard : (N : ℝ)^3 ≤ ((box N \ box (N / 2)).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      box_card_cast, box_card_cast]
    have hinner : (2 * ((N / 2 : ℕ) : ℝ) + 1)^3 ≤ ((N : ℝ) + 1)^3 := by
      gcongr
      exact_mod_cast (show 2 * (N / 2) ≤ N by omega)
    linarith only [hinner, hn, sq_nonneg (N : ℝ), pow_pos hn 3]
  have hs : boxSusceptibility ν N / K ≤
      boxSusceptibility ν N - boxSusceptibility ν (N / 2) := by
    calc
      _ = (N : ℝ)^3 * (boxSusceptibility ν N / (K * (N : ℝ)^3)) := by field_simp
      _ ≤ ((box N \ box (N / 2)).card : ℝ) *
          (boxSusceptibility ν N / (K * (N : ℝ)^3)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _x ∈ box N \ box (N / 2), boxSusceptibility ν N / (K * (N : ℝ)^3) := by simp
      _ ≤ ∑ x ∈ box N \ box (N / 2), spinCorrelation ν x := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [div_le_iff₀ (by positivity), mul_comm]
        exact hlo N hN x (Finset.mem_sdiff.mp hx).1
      _ = _ := Finset.sum_sdiff_eq_sub hsub
  rw [div_le_iff₀ hχ, sub_mul, one_mul, ← div_eq_inv_mul]
  linarith only [hs]

/-- A fixed compact test in the positive time half-space has a strictly positive
reflected second moment in the limit, along the given sequence itself. -/
theorem IsProbeTangent.hasPositiveReflectedPairing {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hN : StrictMono N) (hp : ∀ j, 0 < N j)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    HasPositiveReflectedPairing μ := by
  obtain ⟨q, hq, hratio⟩ := ν.exists_uniform_half_susceptibility_ratio
  obtain ⟨f, c, hfc, hft, hc, hraw⟩ :=
    exists_reflected_plateau_lower_bound_of_ratio ν ν.spinCorrelation_nonneg ν.correlate q hq
  refine ⟨f, hfc, hft, (show 0 < c / 27 by positivity).trans_le ?_⟩
  have hlim : Tendsto (fun j => ∫ ω : TemperedField, ω (reflectTest f) * ω f
      ∂(probeFieldLaw ν selectionProbe (inverseScale N j)).toMeasure) atTop
      (𝓝 (∫ ω : TemperedField, ω (reflectTest f) * ω f ∂μ.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using (hm 2 ![reflectTest f, f]).2.2
  apply ge_of_tendsto hlim
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop 16] with j hj
  have hmesh := isMagnetizationAtMesh (ht.1.1 j)
  obtain ⟨hz, hvar⟩ := ν.selectionProbe_variance (N j) (hp j) hmesh
  rw [probeFieldLaw_product_integral ν _ hmesh, ← div_eq_inv_mul]
  apply (le_div_iff₀ (sq_pos_of_pos hz)).mpr
  calc
    _ ≤ (c / 27) * (27 * ((N j : ℝ)⁻¹)^3 * boxSusceptibility ν (N j)) :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = c * ((N j : ℝ)⁻¹)^3 * boxSusceptibility ν (N j) := by ring
    _ ≤ _ := hraw (N j) hj hmesh (hratio _ (hp j))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
