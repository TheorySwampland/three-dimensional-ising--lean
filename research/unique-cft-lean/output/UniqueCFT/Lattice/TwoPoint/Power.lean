module

public import UniqueCFT.Lattice.TwoPoint.Profile
import IsingI.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Pointwise and locally uniform spin asymptotics for a scale-covariant
tangent. The field has arbitrary variance units and the raw spin ratio
uses the axial covariance at physical distance one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation translationSite)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (spinCorrelation_nonneg)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

/-- Euclidean distance to a point on the positive first axis. -/
theorem radius_axis {s : ℝ} (hs : 0 < s) : radius (Pi.single 0 s : Point 2) = s := by
  have hp : 0 ≤ radius (Pi.single 0 s : Point 2) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hp hs.le).mp
  rw [radius_sq_eq_dotProduct, single_dotProduct, Pi.single_eq_same, sq]

/-- The coefficient of the two-point function in variance units is
the value of the radial kernel at one. -/
theorem pair_power (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    {x : Point 2} (hx : x ≠ 0) :
    K 2 ![0, x] = radius x ^ (-2 * Δ) * radial K 1 := by
  let e : Point 2 := Pi.single 0 1
  have he : radius e = 1 := radius_axis zero_lt_one
  have hn : e ≠ 0 := by
    intro h
    simp [h, radius] at he
  have hf := (similarity_covariant hμ hs hK).two_point_formula he
  have hneg (y : Point 2) : radius (0 - y) = radius y := by simp [radius]
  have hc : radial K 1 = K 2 ![e, 0] := by
    change K 2 ![0, e] = K 2 ![e, 0]
    simpa only [hneg, he, Real.one_rpow, one_mul] using hf 0 e hn.symm
  rw [hf 0 x hx.symm, hneg, hc]

theorem radial_power (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    {s : ℝ} (hs' : 0 < s) :
    radial K s = s ^ (-2 * Δ) * radial K 1 := by
  have hn : (Pi.single 0 s : Point 2) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [hs'.ne'] at this
  exact (pair_power hμ hs hK hn).trans (by rw [radius_axis hs'])

/-- Axial covariance ratios at macroscopic distance s. -/
theorem tendsto_axial_ratio (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    {s : ℝ} (hs' : 0 < s) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun j => axialCorrelation ν ⌊u j / a j⌋₊ / axialCorrelation ν ⌊1 / a j⌋₊)
      atTop (𝓝 (s ^ (-2 * Δ))) := by
  have h := tendsto_axial_quotient hμ hK hs' zero_lt_one hu tendsto_const_nhds
  rwa [radial_power hμ hs hK hs', mul_div_cancel_right₀ _
    (radial_pos hμ hK zero_lt_one).ne'] at h

/-- Positive square roots of the axial spin correlations transform with
one factor of the field dimension. -/
theorem tendsto_sqrt_axial_ratio (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    {s : ℝ} (hs' : 0 < s) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun j => Real.sqrt (axialCorrelation ν ⌊u j / a j⌋₊) /
      Real.sqrt (axialCorrelation ν ⌊1 / a j⌋₊)) atTop (𝓝 (s ^ (-Δ))) := by
  have h := (tendsto_axial_ratio hμ hs hK hs' hu).sqrt
  rw [show -2 * Δ = (-Δ) * ((2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul_natCast hs'.le, Real.sqrt_sq (Real.rpow_pos_of_pos hs' _).le] at h
  exact h.congr fun j => Real.sqrt_div (spinCorrelation_nonneg ν _) _

/-- Conversion from the axial lattice unit to the standard deviation
of the chosen test, without any scaling assumption. -/
theorem tendsto_probe_over_axial (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    Tendsto (fun j => normalization ν p (a j) / Real.sqrt (axialCorrelation ν ⌊1 / a j⌋₊))
      atTop (𝓝 (Real.sqrt (radial K 1))⁻¹) := by
  have hp := (Real.sqrt_pos.mpr (radial_pos hμ hK zero_lt_one)).ne'
  refine ((tendsto_radial hμ hK zero_lt_one).sqrt.inv₀ hp).congr ?_
  intro j
  have ha : 0 ≤ axialCorrelation ν ⌊1 / a j⌋₊ := spinCorrelation_nonneg ν _
  rw [Real.sqrt_div ha, Real.sqrt_sq (show 0 ≤ normalization ν p (a j) from Real.sqrt_nonneg _),
    inv_div]

/-- Changing only the microscopic representatives does not affect the
power law in axial units. -/
theorem tendsto_spin_ratio (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    {x : Point 2} (hx : x ≠ 0) {u : ℕ → Site}
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x)) :
    Tendsto (fun j => spinCorrelation ν (u j) / axialCorrelation ν ⌊1 / a j⌋₊)
      atTop (𝓝 (radius x ^ (-2 * Δ))) := by
  have hn := (radial_pos hμ hK zero_lt_one).ne'
  have ht := (tendsto_lattice_two_point hμ hK hx hu).div (tendsto_radial hμ hK zero_lt_one) hn
  rw [pair_power hμ hs hK hx, mul_div_cancel_right₀ _ hn] at ht
  refine ht.congr' ?_
  filter_upwards [IsingI.eventually_normalization_pos ν p hμ.1] with j hj
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hj.ne') _ _

/-- The real-lattice spin ratio converges uniformly on compact sets of
nonzero displacements with no extra two-sided power hypothesis. -/
theorem locally_uniform_spin_ratio (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    TendstoLocallyUniformlyOn (fun j x => spinCorrelation ν (translationSite (a j) x) /
      axialCorrelation ν ⌊1 / a j⌋₊) (fun x => radius x ^ (-2 * Δ)) atTop {x | x ≠ 0} := by
  have hc : Continuous radius := by unfold radius; fun_prop
  refine locally_uniform_of_converging_arguments
    (fun x hx => (hc.continuousAt.rpow_const
      (Or.inl (radius_pos_of_ne x hx).ne')).continuousWithinAt) ?_
  intro x hx k hk v hv
  have hm : IsVanishingMesh (a ∘ k) := ⟨fun j => hμ.1.1 (k j), hμ.1.2.comp hk⟩
  have ht : IsSubsequentialScalingLimit ν p (a ∘ k) μ := ⟨hm, hμ.2.comp hk⟩
  exact tendsto_spin_ratio ht hs hK hx (tendsto_round hm hv)

end UniqueCFT.TwoPoint
end

