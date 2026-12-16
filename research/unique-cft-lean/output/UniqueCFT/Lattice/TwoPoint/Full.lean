module

public import UniqueCFT.Lattice.TwoPoint.Dimension
import UniqueCFT.Limit.Dilation
import UniqueCFT.Lattice.BubbleFinal
import IsingI.Auxiliary

/-! Spin asymptotics on the full positive mesh. The law fixes the power
of the test normalization, which in turn identifies both the axial and
the off-axis spin ratios. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation translationSite)

/-- Compact-window uniform convergence can be tested on positive meshes. -/
theorem locally_uniform_of_vanishing_mesh {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [PseudoMetricSpace Y] {F : ℝ → X → Y}
    {f : X → Y} {s : Set X} (hs : IsOpen s)
    (h : ∀ a : ℕ → ℝ, IsVanishingMesh a →
      TendstoLocallyUniformlyOn (fun j => F (a j)) f atTop s) :
    TendstoLocallyUniformlyOn F f (𝓝[>] 0) s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hs]
  intro K hsub hc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply eventually_of_vanishing_mesh
  intro a ha
  exact Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mp (h a ha) K hsub hc) ε hε

namespace TwoPoint

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {Δ : ℝ}
    {K : CorrelationKernel}

private theorem full_kernel (hl : IsFullScalingLimit ν p μ) :
    ∃ K, RepresentsSeparatedMoments μ K := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ
    (hl.isSubsequentialScalingLimit ⟨hp, hz⟩)

/-- The endpoint exclusions hold already for each scale-covariant tangent.
The lower endpoint uses strict decay of distance times the radial kernel. -/
theorem strict_dimension_bounds {a : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    1 / 2 < Δ ∧ Δ < 3 / 4 :=
  ⟨dimension_gt_half_of_drop hμ hs hK (radial_drop ν p hμ hK),
    (dimension_bounds hμ hs hK).2⟩

/-- The full mesh without the axial change of units. -/
theorem full_two_point (hl : IsFullScalingLimit ν p μ) (hK : RepresentsSeparatedMoments μ K) :
    TendstoLocallyUniformlyOn
      (fun a x => spinCorrelation ν (translationSite a x) / normalization ν p a ^ 2)
      (fun x => K 2 ![0, x]) (𝓝[>] 0) {x | x ≠ 0} :=
  locally_uniform_of_vanishing_mesh (isOpen_ne_fun continuous_id continuous_const)
    fun _ ha => locally_uniform_two_point (hl.isSubsequentialScalingLimit ha) hK

/-- Asymptotic conversion of the test standard deviation to the axial unit. -/
theorem full_probe_over_axial (hl : IsFullScalingLimit ν p μ)
    (hK : RepresentsSeparatedMoments μ K) :
    Tendsto (fun a => normalization ν p a / Real.sqrt (axialCorrelation ν ⌊1 / a⌋₊))
      (𝓝[>] 0) (𝓝 (Real.sqrt (radial K 1))⁻¹) :=
  tendsto_of_vanishing_mesh fun _ ha =>
    tendsto_probe_over_axial (hl.isSubsequentialScalingLimit ha) hK

/-- The spin ratio in axial units, locally uniformly on the punctured space. -/
theorem full_spin_ratio (hl : IsFullScalingLimit ν p μ) (hΔ : HasScalingExponent ν p Δ) :
    TendstoLocallyUniformlyOn
      (fun a x => spinCorrelation ν (translationSite a x) / axialCorrelation ν ⌊1 / a⌋₊)
      (fun x => radius x ^ (-2 * Δ)) (𝓝[>] 0) {x | x ≠ 0} := by
  obtain ⟨K, hK⟩ := full_kernel (ν := ν) hl
  exact locally_uniform_of_vanishing_mesh (isOpen_ne_fun continuous_id continuous_const)
    fun _ ha => locally_uniform_spin_ratio (hl.isSubsequentialScalingLimit ha)
      (scale_covariant_of_exponent (ν := ν) hl hΔ) hK

/-- Moving positive macroscopic distances in the full axial ratio. -/
theorem full_axial_ratio (hl : IsFullScalingLimit ν p μ) (hΔ : HasScalingExponent ν p Δ)
    {s : ℝ} (hs : 0 < s) {u : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 s)) :
    Tendsto (fun a => axialCorrelation ν ⌊u a / a⌋₊ / axialCorrelation ν ⌊1 / a⌋₊)
      (𝓝[>] 0) (𝓝 (s ^ (-2 * Δ))) := by
  obtain ⟨K, hK⟩ := full_kernel (ν := ν) hl
  refine tendsto_of_vanishing_mesh fun a ha => ?_
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  exact tendsto_axial_ratio (hl.isSubsequentialScalingLimit ha)
    (scale_covariant_of_exponent (ν := ν) hl hΔ) hK hs (hu.comp ht)

/-- In terms of R, the spin ratio uses componentwise integer floors. -/
theorem full_spin_ratio_atTop (hl : IsFullScalingLimit ν p μ) (hΔ : HasScalingExponent ν p Δ) :
    TendstoLocallyUniformlyOn
      (fun R x => spinCorrelation ν (fun i => ⌊R * x i⌋) / axialCorrelation ν ⌊R⌋₊)
      (fun x => radius x ^ (-2 * Δ)) atTop {x | x ≠ 0} := by
  have ho : IsOpen {x : Point 2 | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact ho]
  intro S hsub hc
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
    (full_spin_ratio (ν := ν) hl hΔ) S hsub hc
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually (h ε hε)] with R hR x hx
  have he : translationSite R⁻¹ x = fun i => ⌊R * x i⌋ := by
    funext i
    change ⌊x i / R⁻¹⌋ = ⌊R * x i⌋
    rw [div_inv_eq_mul, mul_comm]
  simpa only [he, div_inv_eq_mul, one_mul] using hR x hx

/-- The axial spin ratios are regularly varying at infinity. -/
theorem full_axial_ratio_atTop (hl : IsFullScalingLimit ν p μ) (hΔ : HasScalingExponent ν p Δ)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R => axialCorrelation ν ⌊s * R⌋₊ / axialCorrelation ν ⌊R⌋₊)
      atTop (𝓝 (s ^ (-2 * Δ))) := by
  have h := full_axial_ratio (ν := ν) hl hΔ hs (u := fun _ => s) tendsto_const_nhds
  simpa only [Function.comp_def, div_inv_eq_mul, one_mul] using
    h.comp tendsto_inv_atTop_nhdsGT_zero

/-- In the axial field unit the exponent is half the spin exponent. -/
theorem full_sqrt_axial_ratio_atTop (hl : IsFullScalingLimit ν p μ)
    (hΔ : HasScalingExponent ν p Δ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R => Real.sqrt (axialCorrelation ν ⌊s * R⌋₊) /
      Real.sqrt (axialCorrelation ν ⌊R⌋₊)) atTop (𝓝 (s ^ (-Δ))) := by
  have h := (full_axial_ratio_atTop (ν := ν) hl hΔ hs).sqrt
  rw [show -2 * Δ = (-Δ) * ((2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul_natCast hs.le, Real.sqrt_sq (Real.rpow_pos_of_pos hs _).le] at h
  exact h.congr fun _ => Real.sqrt_div
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.spinCorrelation_nonneg ν _) _

/-- Full convergence provides a single exponent for the lattice and
continuum asymptotics. No pure-power leading amplitude is assumed. -/
theorem full_spin_asymptotics (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (hl : IsFullScalingLimit ν p μ) :
    ∃ Δ : ℝ, 1 / 2 < Δ ∧ Δ < 3 / 4 ∧ HasScalingExponent ν p Δ ∧ IsScaleCovariant μ Δ ∧
      TendstoLocallyUniformlyOn
        (fun R x => spinCorrelation ν (fun i => ⌊R * x i⌋) / axialCorrelation ν ⌊R⌋₊)
        (fun x => radius x ^ (-2 * Δ)) atTop {x | x ≠ 0} ∧
      ∀ s : ℝ, 0 < s → Tendsto (fun R => Real.sqrt (axialCorrelation ν ⌊s * R⌋₊) /
        Real.sqrt (axialCorrelation ν ⌊R⌋₊)) atTop (𝓝 (s ^ (-Δ))) := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨K, hK⟩ := full_kernel (ν := ν) hl
  obtain ⟨Δ, hΔ, hs⟩ := scaling_limit_has_dimension ν p μ hl
  obtain ⟨hlow, hupp⟩ := strict_dimension_bounds (ν := ν)
    (hl.isSubsequentialScalingLimit (a := a) ⟨hp, hz⟩) hs hK
  exact ⟨Δ, hlow, hupp, hΔ, hs, full_spin_ratio_atTop (ν := ν) hl hΔ,
    fun _ h => full_sqrt_axial_ratio_atTop (ν := ν) hl hΔ h⟩

end TwoPoint
end UniqueCFT
end
