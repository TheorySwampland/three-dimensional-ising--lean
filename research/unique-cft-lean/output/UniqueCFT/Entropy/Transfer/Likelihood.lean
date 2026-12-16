module

public import UniqueCFT.Entropy.Transfer.Vanish
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Moving reference densities for finite observations

A pointwise bound by a sequence of observation densities is sufficient
for convergence of the signed likelihood in L¹. A single integrable
majorant for the microscopic likelihoods is unnecessary.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory Filter
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- A normalized moving envelope with a normalized limit. -/
structure LikelihoodLimit (μ : Measure Y) (D : ℕ → Y → ℝ) (d : Y → ℝ) : Prop where
  nonneg : ∀ n y, 0 ≤ D n y
  integrable : ∀ n, Integrable (D n) μ
  normalized : ∀ n, (∫ y, D n y ∂μ) = 1
  limit : ∀ᵐ y ∂μ, Tendsto (fun n => D n y) atTop (𝓝 (d y))
  limit_integrable : Integrable d μ
  limit_normalized : (∫ y, d y ∂μ) = 1

variable {D : ℕ → Y → ℝ} {d : Y → ℝ}

theorem LikelihoodLimit.comp (h : LikelihoodLimit μ D d) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) : LikelihoodLimit μ (D ∘ r) d :=
  ⟨fun n => h.nonneg (r n), fun n => h.integrable (r n), fun n => h.normalized (r n),
    h.limit.mono fun _ ht => ht.comp hr, h.limit_integrable, h.limit_normalized⟩

/-- Loss of normalization in the limit would invalidate this argument. -/
theorem LikelihoodLimit.abs_integral_zero (h : LikelihoodLimit μ D d)
    {F : ℕ → Y → ℝ} (hf : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : ∀ n y, |F n y| ≤ D n y)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, |F n y| ∂μ) atTop (𝓝 0) := by
  let g (n : ℕ) (y : Y) := min (D n y - |F n y|) (d y)
  have hd : ∀ᵐ y ∂μ, 0 ≤ d y := by
    filter_upwards [h.limit] with y hy
    exact ge_of_tendsto hy (Eventually.of_forall fun n => h.nonneg n _)
  have hg (n : ℕ) : AEStronglyMeasurable (g n) μ :=
    ((h.integrable n).aestronglyMeasurable.sub (hf n).norm).inf
      h.limit_integrable.aestronglyMeasurable
  have hl (n : ℕ) : ∀ᵐ y ∂μ, ‖g n y‖ ≤ d y := by
    filter_upwards [hd] with y hy
    exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg
      (le_min (sub_nonneg.mpr (hb n y)) hy)).trans_le (min_le_right _ _))
  have hu : ∀ᵐ y ∂μ, Tendsto (fun n => g n y) atTop (𝓝 (d y)) := by
    filter_upwards [ht, h.limit] with y hy hdy
    simpa only [abs_zero, sub_zero, min_self] using
      (hdy.sub hy.abs).min (tendsto_const_nhds (x := d y))
  have hlim := tendsto_integral_of_dominated_convergence d hg h.limit_integrable hl hu
  rw [h.limit_normalized] at hlim
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rw [sub_self] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
    (fun n => integral_nonneg fun y => abs_nonneg _) ?_
  intro n
  have hi := (h.integrable n).mono' (hf n) (ae_of_all _ (fun y => by
    rw [Real.norm_eq_abs]; exact hb n y))
  have hi' := h.limit_integrable.mono' (hg n) (hl n)
  have hm := integral_mono hi' ((h.integrable n).sub hi.abs)
    (fun y => min_le_left (D n y - |F n y|) (d y))
  simp only [Pi.sub_apply, integral_sub (h.integrable n) hi.abs, h.normalized] at hm
  exact le_sub_comm.mp hm

end UniqueCFT.Entropy.Transfer
end
