module

public import UniqueCFT.Lattice.Report.Gauge.Isolation
public import UniqueCFT.Lattice.Report.AnnulusHistory
public import UniqueCFT.Lattice.Report.Collar.PinnedCut
import Mathlib.Tactic.Ring

/-! A uniform replacement on an interior shell. Its pairing with every
exterior reading agrees exactly, while its pointwise size is controlled
by the first absolute moment of the original signed statistic. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open Filter MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern readPattern)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {r C : ℝ} {S H T : Finset Site}
  {F G Q : SpinConfiguration → ℝ}

theorem forecast_bound (ν : CriticalState) (h : ∀ x, |kernel ν S H x| ≤ C)
    (hf : SpinLocal S F) (σ : SpinConfiguration) :
    |recordPrediction ν.val S H F σ| ≤ C * (∫ σ, |F σ| ∂ν.val.toMeasure) := by
  let a := readPattern H σ
  let f := fun x : Pattern S => F (extendSpin S x)
  have he : recordPrediction ν.val S H F σ =
      (microscopic ν S).mean (fun x => kernel ν S H (x,a) * f x) := by
    apply mul_left_cancel₀ (pattern_positive ν a).ne'
    change _ * recordMean ν.val S H F a = _
    rw [recordMean_mul_mass,Law.mean,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hk : (microscopic ν S).mass x * ν.val.toMeasure.real (Entropy.cylinder a) *
        kernel ν S H (x,a) = Entropy.Transfer.pair ν.val S H x a :=
      congrFun (congrFun (kernel_weighted ν S H) x) a
    rw [← hk]
    unfold f
    ring
  have hm : (microscopic ν S).mean (fun x => |f x|) = ∫ σ, |F σ| ∂ν.val.toMeasure := by
    rw [micro_mean]
    exact integral_congr_ae (.of_forall fun σ => congrArg abs (hf.factor σ))
  rw [he,← hm,← Law.mean_const_mul]
  refine ((microscopic ν S).abs_mean_le _).trans ((microscopic ν S).mean_mono ?_)
  intro x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)

theorem exists_forecast (ν : CriticalState) (hr : 0 < r) (hu : r < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ (z : Site) (F : SpinConfiguration → ℝ),
      SpinLocal (translate (D • z) (Annulus.core r (D : ℝ)⁻¹)) F →
      ∃ Q : SpinConfiguration → ℝ, SpinLocal (Seam.cell D z) Q ∧
        (∀ σ, |Q σ| ≤ C * (∫ τ, |F τ| ∂ν.val.toMeasure)) ∧
        ∀ (T : Finset Site) (G : SpinConfiguration → ℝ), SpinLocal T G →
          Disjoint T (Seam.cell D z) →
          (∫ σ, F σ * G σ ∂ν.val.toMeasure) = ∫ σ, Q σ * G σ ∂ν.val.toMeasure := by
  obtain ⟨R,hR,hR'⟩ := exists_between hu
  obtain ⟨C,hC,hk⟩ := exists_kernel_clearance ν hr hR
  have hlim : Tendsto (fun D : ℕ => (D : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,hk,hlim.eventually (Annulus.eventually_radius_lt hr hR)]
    with D hD hd hl z F hf
  let S := translate (D • z) (Annulus.core r (D : ℝ)⁻¹)
  let n := Annulus.radius R (D : ℝ)⁻¹
  let H := Transfer.shell (D • z) n
  have ha : 0 < (D : ℝ)⁻¹ := by positivity
  have hS : ∀ i ∈ S, latticeRadius (i - D • z) < n :=
    fun _ hi => (Annulus.mem_core.mp (mem_translate.mp hi)).trans_lt hl
  have hH : H ⊆ Seam.cell D z := by
    refine Finset.Subset.trans ?_ (Seam.core_subset_cell ha (inv_mul_cancel₀ (by positivity))
      (hr.trans hR) hR' z)
    exact fun _ hi => mem_translate.mpr (Annulus.mem_core.mpr (Transfer.mem_shell.mp hi).le)
  refine ⟨recordPrediction ν.val S H F, (recordPrediction_local _ _ _ _).mono hH,
    forecast_bound ν (hd z H (fun _ hi => (Transfer.mem_shell.mp hi).ge)) hf,?_⟩
  intro T G hg ht
  have hs := Transfer.separates_shell ν hS (B := T)
    (fun _ hj => cell_clearance hD (hr.trans hR) hR' ht hj)
  simpa only [mul_one] using Collar.cut_predict ν hs hf hg (H := fun _ => 1)
    (fun _ _ _ => rfl)

theorem integral_le_of_forecast (hq : SpinLocal H Q) (hg : SpinLocal T G)
    (hp : ∀ σ, 0 ≤ F σ) (hn : ∀ σ, 0 ≤ G σ)
    (hb : ∀ σ, |Q σ| ≤ C * (∫ τ, |F τ| ∂ν.val.toMeasure))
    (he : (∫ σ, F σ * G σ ∂ν.val.toMeasure) = ∫ σ, Q σ * G σ ∂ν.val.toMeasure) :
    (∫ σ, F σ * G σ ∂ν.val.toMeasure) ≤
      C * (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, G σ ∂ν.val.toMeasure) := by
  simp only [abs_of_nonneg (hp _)] at hb
  rw [he,← integral_const_mul]
  exact integral_mono ((hq.product hg).integrable ν.val) ((hg.integrable ν.val).const_mul _)
    fun σ => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb σ)) (hn σ)

end UniqueCFT.Report.Gauge
end
