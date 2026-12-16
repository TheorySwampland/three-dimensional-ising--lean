module

public import UniqueCFT.Lattice.TwoPoint.Pointwise
public import UniqueCFT.Field.RadialBasic
import UniqueCFT.Lattice.BubblePower
import NonGaussianQFT.Sliding.Actual
import IsingI.Moments

/-! Axial profile estimates for every subsequential field law.
The constants in the lattice comparison estimates work simultaneously
for every test, every vanishing mesh and every smooth representative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (axial_antitone axial_sliding)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- Sampling a fixed macroscopic distance gives the radial profile. -/
theorem tendsto_radial (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun j => axialCorrelation ν ⌊s / a j⌋₊ / normalization ν p (a j) ^ 2)
      atTop (𝓝 (radial K s)) :=
  tendsto_axial_two_point hμ hK hs tendsto_const_nhds

/-- Axial monotonicity survives the continuum limit. -/
theorem radial_antitone (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) : AntitoneOn (radial K) (Set.Ioi 0) := by
  intro r hr R hR hle
  refine le_of_tendsto_of_tendsto' (tendsto_radial hμ hK hR)
    (tendsto_radial hμ hK hr) (fun j => ?_)
  exact div_le_div_of_nonneg_right (axial_antitone ν
    (Nat.floor_mono (div_le_div_of_nonneg_right hle (hμ.1.1 j).le))) (sq_nonneg _)

/-- The axial lattice infrared estimate gives a uniform bound on growth
of distance times the covariance for all limiting fields. -/
theorem radial_sliding (ν : CriticalState) :
    ∃ E : ℝ, 0 < E ∧ ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
      {K : CorrelationKernel}, IsSubsequentialScalingLimit ν p a μ →
      RepresentsSeparatedMoments μ K → ∀ r R : ℝ, 0 < r → r ≤ R →
      R * radial K R ≤ E * (r * radial K r) := by
  obtain ⟨E, hE, hb⟩ := axial_sliding ν
  refine ⟨E, hE, ?_⟩
  intro p a μ K hμ hK r R hr hle
  have hseq (s : ℝ) (hs : 0 < s) :=
    (tendsto_floor_distance hμ.1 hs tendsto_const_nhds).mul (tendsto_radial hμ hK hs)
  refine le_of_tendsto_of_tendsto (hseq R (hr.trans_le hle)) ((hseq r hr).const_mul E) ?_
  filter_upwards [hμ.1.2.eventually_le_const hr] with j hj
  have ha := hμ.1.1 j
  have hlow : 0 < ⌊r / a j⌋₊ := Nat.floor_pos.mpr ((one_le_div ha).mpr hj)
  have h := hb _ hlow _ (Nat.floor_mono (div_le_div_of_nonneg_right hle ha.le))
  have h' := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (sq_nonneg (normalization ν p (a j)))) ha.le
  convert h' using 1 <;> ring

/-- Clustering of the two-point kernel follows quantitatively from the
lattice bound. No monotonicity argument at infinity is needed. -/
theorem radial_tendsto_zero (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    Tendsto (radial K) atTop (𝓝 0) := by
  obtain ⟨E, _, h⟩ := radial_sliding ν
  have ht : Tendsto (fun t : ℝ => E * (1 * radial K 1) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact radial_nonneg hμ hK ht
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (le_div_iff₀' (zero_lt_one.trans_le ht)).mpr (h hμ hK 1 t zero_lt_one ht)

/-- The strict lower power inherited from the square bubble estimate
holds between all positive radii, uniformly over all tangents. -/
theorem radial_power_lower (ν : CriticalState) :
    ∃ β C : ℝ, 1 < β ∧ β < 3/2 ∧ 0 < C ∧ ∀ {p : NormalizationTest}
      {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel},
      IsSubsequentialScalingLimit ν p a μ → RepresentsSeparatedMoments μ K →
      ∀ r R : ℝ, 0 < r → r ≤ R → (r / R) ^ β * radial K r ≤ C * radial K R := by
  obtain ⟨β, C, hβ, hβ', hC, h⟩ := axial_lower_power ν
  refine ⟨β, C, hβ, hβ', hC, ?_⟩
  intro p a μ K hμ hK r R hr hle
  refine le_of_tendsto_of_tendsto ((tendsto_radial hμ hK hr).const_mul ((r/R)^β))
    ((tendsto_radial hμ hK (hr.trans_le hle)).const_mul C) ?_
  filter_upwards [hμ.1.2.eventually_le_const hr] with j hj
  have ha := hμ.1.1 j
  have hb := h (r / a j) (R / a j) ((one_le_div ha).mpr hj)
    (div_le_div_of_nonneg_right hle ha.le)
  rw [div_div_div_cancel_right₀ ha.ne'] at hb
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hb
    (sq_nonneg (normalization ν p (a j)))

/-- Strict positivity at a single separation propagates to shorter
distances by monotonicity and to longer ones by the lower power estimate. -/
theorem radial_pos (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {s : ℝ} (hs : 0 < s) :
    0 < radial K s := by
  obtain ⟨r, hr, hpos⟩ := radial_positive_somewhere hμ hK
  rcases le_total s r with hle | hle
  · exact hpos.trans_le (radial_antitone hμ hK hs hr hle)
  obtain ⟨β, C, _, _, hC, hl⟩ := radial_power_lower ν
  exact pos_of_mul_pos_right
    ((mul_pos (Real.rpow_pos_of_pos (div_pos hr hs) β) hpos).trans_le (hl hμ hK r s hr hle)) hC.le

/-- Ratios in axial units converge even before a dimension has been
identified. Both macroscopic radii can vary with the mesh. -/
theorem tendsto_axial_quotient (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun j => axialCorrelation ν ⌊u j / a j⌋₊ / axialCorrelation ν ⌊v j / a j⌋₊)
      atTop (𝓝 (radial K s / radial K t)) := by
  have h := (tendsto_axial_two_point hμ hK hs hu).div
    (tendsto_axial_two_point hμ hK ht hv) (radial_pos hμ hK ht).ne'
  apply h.congr'
  filter_upwards [IsingI.eventually_normalization_pos ν p hμ.1] with j hj
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hj.ne') _ _

end UniqueCFT.TwoPoint
end

