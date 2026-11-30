module

public import NonzeroQFT.HankelLaplaceEnergy
public import NonzeroQFT.HankelLaplaceHolomorphic
public import NonzeroQFT.HankelLaplaceUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Positive-time interpolation of finite Hausdorff spectra on all reciprocal integer meshes. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open Filter Set MeasureTheory
open scoped Topology NNReal

local notation "U" => Icc (0 : ℝ) 1

private def intervalPower (k : ℕ) (x : U) : U :=
  ⟨(x : ℝ) ^ k, pow_nonneg x.2.1 _, pow_le_one₀ x.2.1 x.2.2⟩

private theorem continuous_intervalPower (k : ℕ) : Continuous (intervalPower k) :=
  (continuous_subtypeVal.pow k).subtype_mk _

/-- The power integral varies continuously with strictly positive time. -/
theorem continuousOn_unitInterval_rpowIntegral (μ : FiniteMeasure U) :
    ContinuousOn (fun t : ℝ => ∫ x : U, (x : ℝ) ^ t ∂(μ : Measure _)) (Ioi 0) := by
  apply continuousOn_of_dominated (bound := fun _ => 1)
  · intro t ht
    exact ((Real.continuous_rpow_const ht.le).comp continuous_subtypeVal).aestronglyMeasurable
  · intro t ht
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg x.2.1 _)]
      exact Real.rpow_le_one x.2.1 x.2.2 ht.le
  · exact integrable_const _
  · exact ae_of_all _ fun x t ht =>
      (continuousAt_const.rpow continuousAt_id (Or.inr ht)).continuousWithinAt

/-- If every reciprocal integer mesh has a Hausdorff spectrum, one finite measure
represents the continuous interpolation at every nonnegative time. -/
theorem exists_unitIntervalMeasure_of_meshMoments
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Ioi 0))
    (hmesh : ∀ k : ℕ, 0 < k → ∃ μ : FiniteMeasure U,
      ∀ n : ℕ, (∫ x : U, (x : ℝ) ^ n ∂(μ : Measure _)) = F (n / (k : ℝ))) :
    ∃ μ : FiniteMeasure U,
      ∀ t : ℝ, 0 ≤ t → (∫ x : U, (x : ℝ) ^ t ∂(μ : Measure _)) = F t := by
  obtain ⟨μ, hμ⟩ := hmesh 1 Nat.zero_lt_one
  have hnat (n : ℕ) : (∫ x : U, (x : ℝ) ^ n ∂(μ : Measure _)) = F n := by simpa using hμ n
  have hgrid (n k : ℕ) (hk : 0 < k) :
      (∫ x : U, (x : ℝ) ^ ((n : ℝ) / k) ∂(μ : Measure _)) = F (n / (k : ℝ)) := by
    obtain ⟨ν, hν⟩ := hmesh k hk
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hmeas := (continuous_intervalPower k).measurable.aemeasurable (μ := (ν : Measure _))
    have heq : ν.map (intervalPower k) = μ := by
      apply unitInterval_eq_of_moments
      intro j
      rw [FiniteMeasure.toMeasure_map, integral_map (f := fun x : U => (x : ℝ) ^ j) hmeas
        (continuous_subtypeVal.pow j).aestronglyMeasurable]
      change (∫ x : U, ((x : ℝ) ^ k) ^ j ∂(ν : Measure _)) = _
      simp_rw [← pow_mul]
      rw [hν, hnat, Nat.cast_mul, mul_div_cancel_left₀ _ hk']
    rw [← heq, FiniteMeasure.toMeasure_map]
    have hr := (Real.continuous_rpow_const (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k))).comp
      (continuous_subtypeVal : Continuous (Subtype.val : U → ℝ))
    rw [integral_map (f := fun x : U => (x : ℝ) ^ ((n : ℝ) / k)) hmeas
      hr.aestronglyMeasurable, ← hν n]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    change ((x : ℝ) ^ k) ^ ((n : ℝ) / k) = _
    rw [← Real.rpow_natCast_mul x.2.1, show (k : ℝ) * ((n : ℝ) / k) = n by field_simp,
      Real.rpow_natCast]
  refine ⟨μ, fun t ht => ?_⟩
  obtain rfl | ht := eq_or_lt_of_le ht
  · simpa using hnat 0
  let g (k : ℕ) := (⌊t * k⌋₊ : ℝ) / k
  have hg : Tendsto g atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  have hlim := ((continuousOn_unitInterval_rpowIntegral μ).continuousAt
    (isOpen_Ioi.mem_nhds ht)).tendsto.comp hg
  apply tendsto_nhds_unique hlim
  apply ((hcont.continuousAt (isOpen_Ioi.mem_nhds ht)).tendsto.comp hg).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (hgrid _ _ hk).symm

/-- A continuous function with finite Hausdorff spectra on reciprocal integer meshes
is the Laplace transform of a finite positive energy measure. Its extension to the
right half-plane obeys the sharp bound by the value at the real part. -/
theorem exists_laplaceExtension_of_meshMoments
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Ici 0))
    (hmesh : ∀ k : ℕ, 0 < k → ∃ μ : FiniteMeasure U,
      ∀ n : ℕ, (∫ x : U, (x : ℝ) ^ n ∂(μ : Measure _)) = F (n / (k : ℝ))) :
    ∃ (ρ : FiniteMeasure ℝ≥0) (G : ℂ → ℂ),
      (∀ t : ℝ, 0 ≤ t → (∫ E : ℝ≥0, Real.exp (-t * E) ∂ρ.toMeasure) = F t) ∧
      DifferentiableOn ℂ G {z : ℂ | 0 < z.re} ∧
      (∀ t : ℝ, 0 ≤ t → G t = (F t : ℂ)) ∧
      ∀ z : ℂ, 0 < z.re → ‖G z‖ ≤ F z.re ∧ F z.re ≤ F 0 := by
  obtain ⟨μ, hμ⟩ := exists_unitIntervalMeasure_of_meshMoments (hcont.mono Ioi_subset_Ici_self) hmesh
  obtain ⟨ρ, hρ⟩ := exists_finiteEnergyMeasure μ
  have he (t : ℝ) (ht : 0 < t) := (hρ t ht).trans (hμ t ht.le)
  refine ⟨ρ, unitIntervalPowerIntegral μ, ?_, differentiableOn_unitIntervalPowerIntegral μ, ?_, ?_⟩
  · intro t ht
    obtain rfl | ht := eq_or_lt_of_le ht
    · exact finiteEnergyIntegral_eq_zeroTime ρ (hcont 0 (mem_Ici.mpr le_rfl)) he
    · exact he t ht
  · intro t ht
    rw [unitIntervalPowerIntegral_ofReal, hμ t ht]
  · intro z hz
    refine ⟨(norm_unitIntervalPowerIntegral_le μ z hz).trans_eq (hμ z.re hz.le), ?_⟩
    rw [← hμ z.re hz.le, ← hμ 0 le_rfl]
    simp only [Real.rpow_zero]
    apply integral_mono _ (integrable_const _)
    · exact fun x => Real.rpow_le_one x.2.1 x.2.2 hz.le
    · exact ((Real.continuous_rpow_const hz.le).comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end NonzeroQFT
