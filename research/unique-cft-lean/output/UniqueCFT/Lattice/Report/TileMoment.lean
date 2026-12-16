module

public import UniqueCFT.Lattice.Report.AtField
public import UniqueCFT.Lattice.Sharp.Window
public import UniqueCFT.Lattice.Sharp.TileTrace
import IsingI.Moments
import Mathlib.Tactic.Linarith

/-! A fixed real test approximates a whole tile measurement uniformly
on meshes approaching the selected field law. The dose is expressed
in physical length units, so only the axial two-point limit is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter Sharp QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {K : CorrelationKernel}
  {h ρ ε : ℝ}

theorem exists_tile_mean_bound (ν : CriticalState) (p : NormalizationTest)
    (hh : 0 < h) (k : Site) :
    ∃ M > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ σ, |windowSpin ν p a (tile a h k) σ| ∂ν.val.toMeasure) ≤ M := by
  obtain ⟨C, hc, hC⟩ := exists_window_moment_right ν p (add_pos hh hh)
  let M := Real.sqrt (C * (h ^ 3 + 1))
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M, hM, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC,
    (tendsto_cube_count_right hh (latticePoint h k)).eventually_le_const (lt_add_one _)]
    with a ha ht hb
  change 0 < a at ha
  have hd (i : Site) (hi : i ∈ tile a h k) (j : Site) (hj : j ∈ tile a h k) :
      dist (latticePoint a i) (latticePoint a j) ≤ h + h :=
    (dist_triangle_right _ _ (latticePoint h k)).trans
      (add_le_add (cube_close ha hh hi) (cube_close ha hh hj))
  have hs := ht _ hd (fun _ => 1) (by simp)
  simp only [one_mul] at hs
  have hx := continuous_windowSpin ν p a (tile a h k)
  refine Observation.integral_abs_le_of_sq
    ((memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr
      ((hx.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))) hM.le ?_
  rw [show M ^ 2 = C * (h ^ 3 + 1) from Real.sq_sqrt (by positivity)]
  exact hs.trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hb hc.le))

theorem eventually_trace_close (hk : RepresentsSeparatedMoments μ K)
    (hh : 0 < h) (hρ : 0 < ρ) (k : Site) (he : 0 < ε) :
    ∀ᶠ a in atField ν p μ,
      |traceFactor ν p a (ρ / a) (tile a h k).card - limitFactor K ρ (h ^ 3)| ≤ ε := by
  apply eventually_atField
  intro a ha
  have hl : Tendsto (fun n => a n * (ρ / a n)) atTop (𝓝 ρ) :=
    tendsto_const_nhds.congr fun n => (mul_div_cancel₀ _ (ha.1.1 n).ne').symm
  exact (Metric.tendsto_nhds.mp (tendsto_traceFactor ha hk hρ (pow_pos hh 3)
    hl (tendsto_tile_count ha.1 hh k)) ε he).mono fun _ hb => by
      rw [Real.dist_eq] at hb
      exact hb.le

theorem exists_scaled_tile_test (ν : CriticalState) (p : NormalizationTest)
    (hk : RepresentsSeparatedMoments μ K) (hh : 0 < h) (hρ : 0 < ρ)
    (k : Site) (he : 0 < ε) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ {x | translationSite h x = k} ∧
      ∀ᶠ a in atField ν p μ,
        (∫ σ, |traceFactor ν p a (ρ / a) (tile a h k).card *
          windowSpin ν p a (tile a h k) σ -
          limitFactor K ρ (h ^ 3) * normalizedMagnetization ν p a σ g| ∂ν.val.toMeasure) ≤ ε := by
  let L := limitFactor K ρ (h ^ 3)
  obtain ⟨M, hM, hm⟩ := exists_tile_mean_bound ν p hh k
  obtain ⟨g, hg, hu, ht⟩ := exists_tile_test ν p hh k
    (show 0 < ε / 2 / (|L| + 1) by positivity)
  refine ⟨g, hg, hu, ?_⟩
  filter_upwards [atField_pos, ht.filter_mono inf_le_left, hm.filter_mono inf_le_left,
    eventually_trace_close hk hh hρ k (show 0 < ε / 2 / M by positivity)]
    with a ha ht' hm' hx
  let A := traceFactor ν p a (ρ / a) (tile a h k).card
  let u := windowSpin ν p a (tile a h k)
  let v := fun σ => normalizedMagnetization ν p a σ g
  have hu' : Continuous u := continuous_windowSpin _ _ _ _
  have hv : Continuous v := by
    unfold v
    simp_rw [normalized_on_tile ν p ha hh hu]
    exact (continuous_finsetSum _ fun i _ => (continuous_spinValue i).const_mul _).const_mul _
  have hi (w : SpinConfiguration → ℝ) (hw : Continuous w) : Integrable w ν.val.toMeasure :=
    hw.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ := hi _ (hu'.abs.const_mul |A - L|)
  have h₂ := hi _ ((hu'.sub hv).abs.const_mul |L|)
  refine (integral_mono (hi _ (((hu'.const_mul A).sub (hv.const_mul L)).abs))
    (h₁.add h₂) ?_).trans ?_
  · intro σ
    change |A * u σ - L * v σ| ≤ |A - L| * |u σ| + |L| * |u σ - v σ|
    rw [← abs_mul, ← abs_mul, sub_mul, mul_sub]
    exact abs_sub_le _ _ _
  rw [integral_add' h₁ h₂, integral_const_mul, integral_const_mul]
  rw [← add_halves ε]
  exact add_le_add ((mul_le_mul_of_nonneg_left hm' (abs_nonneg _)).trans
    ((le_div_iff₀ hM).mp hx))
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (integral_nonneg (fun _ => abs_nonneg _))).trans
      ((le_div_iff₀' (by positivity : 0 < |L| + 1)).mp ht'))

end UniqueCFT.Report
end
