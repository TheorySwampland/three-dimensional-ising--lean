module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.OfScalars

/-! Complexification of a real-analytic scalar germ. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology

/-- A real-analytic scalar germ extends to a complex-analytic germ at the same point. -/
theorem exists_complex_extension_of_real_analyticAt {f : ℝ → ℝ} {t : ℝ}
    (h : AnalyticAt ℝ f t) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G t ∧ ∀ᶠ u : ℝ in 𝓝 t, G u = (f u : ℂ) := by
  obtain ⟨p, r, hp⟩ := h
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => (p.coeff n : ℂ))
  have hnorm (n : ℕ) : ‖q n‖ = ‖p n‖ := by
    simp [q, FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hrad : q.radius = p.radius := by
    simp only [FormalMultilinearSeries.radius, hnorm]
  have hr : r ≤ q.radius := hrad ▸ hp.r_le
  refine ⟨fun z => q.sum (z - t), ⟨q, r, hr, hp.r_pos, ?_⟩, ?_⟩
  · intro z hz
    simpa only [add_sub_cancel_left] using q.hasSum (Metric.eball_subset_eball hr hz)
  · have ht : Tendsto (fun u : ℝ => u - t) (𝓝 t) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ => u - t) t := by fun_prop
      simpa only [ContinuousAt, sub_self] using hc
    filter_upwards [ht.eventually (Metric.eball_mem_nhds (x := 0) hp.r_pos)] with u hu
    have hf : f u = p.sum (u - t) := by
      simpa only [← add_sub_assoc, add_sub_cancel_left] using hp.sum hu
    rw [hf]
    simp only [← Complex.ofReal_sub, FormalMultilinearSeries.sum, Complex.ofReal_tsum,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, q, FormalMultilinearSeries.coeff_ofScalars,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
