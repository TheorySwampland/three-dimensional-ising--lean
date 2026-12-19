module

public import StressTensor.IsingIII.WardCharge.Observable.Density.Span
import UniqueCFT.Analysis.Signed.Clip
import UniqueCFT.Analysis.Signed.Vector
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Approximation in first absolute moment. Clip the observable in its own
local sigma algebra, then approximate the clipped vector in the real Hilbert
space by a finite linear combination of separated magnetic products. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField localField_le measurable_eval)
open scoped Topology RealInnerProductSpace

open UniqueCFT.Signed (clip clip_abs tendsto_clip size_le_norm)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {U : Set (Point 2)} {F : TemperedField → ℝ}

private theorem tendsto_truncation_error (hF : UniqueCFT.Signed.Reading μ.toMeasure (localField U) F) :
    Tendsto (fun n => ∫ ω, |clip n (F ω) - F ω| ∂μ.toMeasure) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n ω => |clip n (F ω) - F ω|) (f := fun _ => (0 : ℝ))
    (fun ω => |F ω| + |F ω|) (fun n =>
      ((hF.clipped n).integrable.sub hF.integrable).abs.aestronglyMeasurable)
    (hF.integrable.abs.add hF.integrable.abs) (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add_left (clip_abs n _) _))
    (Eventually.of_forall fun ω => by simpa using ((tendsto_clip (F ω)).sub_const (F ω)).abs)
  simpa using h

private theorem integral_abs_sub_le_dist (X : Lp ℝ 2 μ.toMeasure) (hf : MemLp F 2 μ.toMeasure) :
    (∫ ω, |X ω - F ω| ∂μ.toMeasure) ≤ dist X (hf.toLp F) := by
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) (size_le_norm _)
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub X (hf.toLp F), hf.coeFn_toLp] with ω hω hω'
  simp only [hω, Pi.sub_apply, hω']

/-- First-moment density in the actual field law. The approximants are
vectors in the algebraic span, with no bound on the degree or on the size
of the open region. -/
theorem approximate_local (h : IsMagneticCFTLimit ν z μ R Δ) (hU : IsOpen U)
    (hm : AEStronglyMeasurable[localField U] F μ.toMeasure) (hi : Integrable F μ.toMeasure) :
    ∃ u : ℕ → Lp ℝ 2 μ.toMeasure, (∀ n, u n ∈ Submodule.span ℝ (testProducts μ U)) ∧
      Tendsto (fun n => ∫ ω, |u n ω - F ω| ∂μ.toMeasure) atTop (𝓝 0) := by
  have hF : UniqueCFT.Signed.Reading μ.toMeasure (localField U) F := ⟨hm, hi⟩
  let X (n : ℕ) := (hF.clip_two n).toLp _
  have hx (n : ℕ) : X n ∈ closure (Submodule.span ℝ (testProducts μ U) :
      Set (Lp ℝ 2 μ.toMeasure)) :=
    testProducts_total h hU (mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((hF.clipped n).measurable.congr (hF.clip_two n).coeFn_toLp.symm))
  obtain ⟨d, _, hd, hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hu hdist using fun n => Metric.mem_closure_iff.mp (hx n) (d n) (hd n)
  have ht := hd0.add (tendsto_truncation_error hF)
  rw [add_zero] at ht
  refine ⟨u, hu, squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) ?_ ht⟩
  intro n
  have hu' := (Lp.memLp (u n)).integrable (show (1 : ENNReal) ≤ 2 by norm_num)
  have hc := (hF.clipped n).integrable
  have hle : (∫ ω, |u n ω - clip n (F ω)| ∂μ.toMeasure) ≤ d n := by
    refine (integral_abs_sub_le_dist (u n) (hF.clip_two n)).trans ?_
    rw [dist_comm]
    exact (hdist n).le
  refine le_trans ?_ (add_le_add_left hle _)
  have h₁ : Integrable (fun ω => |u n ω - clip n (F ω)|) μ.toMeasure := (hu'.sub hc).abs
  have h₂ : Integrable (fun ω => |clip n (F ω) - F ω|) μ.toMeasure := (hc.sub hi).abs
  rw [← integral_add h₁ h₂]
  exact integral_mono (hu'.sub hi).abs (h₁.add h₂) fun _ => abs_sub_le _ _ _

end StressTensor.IsingIII.WardCharge.Observable
end
