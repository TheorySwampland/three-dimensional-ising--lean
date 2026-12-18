module

public import QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition
public import UniqueCFT.Lattice.TwoPoint.Pointwise
import UniqueCFT.Lattice.TwoPoint.Full
import UniqueCFT.Limit.TestChange
import UniqueCFT.Field.Scale
import IsingI.Moments

/-! Transfer results proved in variance units to the actual unit z(a) in the
stress problem. No choice of canonical witness or pure-power amplitude. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor} {Δ : ℝ}

/-- The strict dimension bounds hold for *every* normalized conformal witness. -/
theorem dimension_bounds (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hc : IsNormalizedConformalField μ Δ) : 1 / 2 < Δ ∧ Δ < 3 / 4 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨c, _, hp⟩ := exists_full_scaling_limit_of_weak hl hn p
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨hs, K, hK, _⟩ := hc
  exact TwoPoint.strict_dimension_bounds (ν := ν)
    (hp.isSubsequentialScalingLimit (a := a) ⟨ha, ht⟩)
    (scale_covariant_rescale hs c) (hK.rescale c)

/-- Conversion for any sequence of lattice observables of magnetic degree m.
The limiting power of the probe standard deviation cancels the same power
in the rescaled continuum kernel. -/
theorem transfer_probe (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (p : NormalizationTest) {m : ℕ} {a : ℕ → ℝ} (ha : IsVanishingMesh a)
    {G : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun j => G j / normalization ν p (a j) ^ m) atTop
      (𝓝 ((Real.sqrt (∫ ω : TemperedField, (ω p.test) ^ 2 ∂μ.toMeasure))⁻¹ ^ m * L))) :
    Tendsto (fun j => (z (a j) : ℝ) ^ m * G j) atTop (𝓝 L) := by
  obtain ⟨hp, ht⟩ := full_weak_limit_scale hl hn p
  have hmesh : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  have H := ((ht.comp hmesh).pow m).mul h
  rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hp.ne')] at H
  refine H.congr' ?_
  filter_upwards [IsingI.eventually_normalization_pos ν p ha] with j hj
  simp only [Function.comp_apply, mul_pow, mul_assoc]
  rw [mul_div_cancel₀ _ (pow_ne_zero m hj.ne')]

/-- Physical two-point limit for any moving microscopic representative. -/
theorem pair_along (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K)
    {a : ℕ → ℝ} (ha : IsVanishingMesh a) {x : Point 2} (hx : x ≠ 0)
    {u : ℕ → Site} (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x)) :
    Tendsto (fun j => (z (a j) : ℝ) ^ 2 * spinCorrelation ν (u j)) atTop (𝓝 (K 2 ![0, x])) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  apply transfer_probe hl hn p ha
  exact tendsto_lattice_two_point (ν := ν)
    ((full_scaling_limit_of_weak hl hn p).isSubsequentialScalingLimit ha) (hK.rescale _) hx hu

/-- A full, positive-real mesh limit, including representatives that are
not nearest sites. Only the nonzero physical displacement matters. -/
theorem pair_limit (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hc : IsNormalizedConformalField μ Δ) {x : Point 2} (hx : x ≠ 0)
    {u : ℝ → Site} (hu : Tendsto (fun a => latticePoint a (u a)) (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun a => (z a : ℝ) ^ 2 * spinCorrelation ν (u a))
      (𝓝[>] 0) (𝓝 (radius x ^ (-2 * Δ))) := by
  obtain ⟨_, K, hK, _, hunit⟩ := hc
  have hr : radius (0 - x) = radius x := by simp [radius]
  rw [← hr, ← hunit 0 x (Ne.symm hx)]
  apply tendsto_of_vanishing_mesh
  intro a ha
  exact pair_along hl hn hK ha hx (u := u ∘ a)
    (hu.comp (tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩))

/-- The actual axial spin covariance recovers the same magnetic unit as
the normalized continuum law, along the full mesh. -/
theorem axial_limit (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hc : IsNormalizedConformalField μ Δ) {s : ℝ} (hs : 0 < s)
    {v : ℝ → ℝ} (hv : Tendsto v (𝓝[>] 0) (𝓝 s)) :
    Tendsto (fun a => (z a : ℝ) ^ 2 * axialCorrelation ν ⌊v a / a⌋₊)
      (𝓝[>] 0) (𝓝 (s ^ (-2 * Δ))) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨_, K, hK, _, hunit⟩ := hc
  have hs' : (0 : Point 2) ≠ Pi.single 0 s := by
    intro h
    have e := congrFun h 0
    simp [hs.ne] at e
  have hr : radius (0 - (Pi.single 0 s : Point 2)) = s := by
    simpa [radius] using TwoPoint.radius_axis hs
  have he : K 2 ![0, Pi.single 0 s] = s ^ (-2 * Δ) := by rw [hunit _ _ hs', hr]
  rw [← he]
  apply tendsto_of_vanishing_mesh
  intro a ha
  apply transfer_probe hl hn p ha
  exact tendsto_axial_two_point (ν := ν)
    ((full_scaling_limit_of_weak hl hn p).isSubsequentialScalingLimit ha)
    (hK.rescale _) hs (v := v ∘ a)
    (hv.comp (tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩))

theorem axial_unit (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hc : IsNormalizedConformalField μ Δ) :
    Tendsto (fun a => (z a : ℝ) * Real.sqrt (axialCorrelation ν ⌊1 / a⌋₊))
      (𝓝[>] 0) (𝓝 1) := by
  have h := (axial_limit hl hn hc zero_lt_one (v := fun _ => 1) tendsto_const_nhds).sqrt
  rw [Real.one_rpow, Real.sqrt_one] at h
  exact h.congr fun a => by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (z a).property.le]

end StressTensor
end
