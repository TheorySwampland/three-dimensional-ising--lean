module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! A fixed-aperture bound gives domination. The time after which
the smaller estimate holds may depend on the sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Splice

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : ℕ → Ω → ℝ} {C D ε : ℝ}

theorem eventual_integral (hm : ∀ n, Measurable (F n)) (hp : ∀ n x, 0 ≤ F n x)
    (hu : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, F n x ≤ C)
    (hD : 0 ≤ D) (hl : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, F n x ≤ D)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, Integrable (F n) μ ∧ (∫ x, F n x ∂μ) ≤ μ.real Set.univ * D + ε := by
  let G (n : ℕ) (x : Ω) := max (F n x - D) 0
  have hg (n) : Measurable (G n) := ((hm n).sub_const D).sup measurable_const
  have h₀ (n x) : 0 ≤ G n x := le_max_right _ _
  have h₁ (n x) : G n x ≤ F n x := max_le (sub_le_self _ hD) (hp n x)
  have hu' : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖G n x‖ ≤ C := by
    filter_upwards [hu] with n hn
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (h₀ n x)]
    exact (h₁ n x).trans hx
  have hv : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun n => (hg n).aestronglyMeasurable) hu' (integrable_const _) ?_
    filter_upwards [hl] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun n hn => (max_eq_right (sub_nonpos.mpr hn)).symm)
  rw [integral_zero] at hv
  filter_upwards [hu,hu',hv.eventually_le_const he] with n hn hg' h
  have hi : Integrable (F n) μ := Integrable.of_bound (hm n).aestronglyMeasurable C
    (hn.mono fun x hx => by rw [Real.norm_eq_abs,abs_of_nonneg (hp n x)]; exact hx)
  have hj := Integrable.of_bound (hg n).aestronglyMeasurable C hg'
  refine ⟨hi,?_⟩
  have hh := integral_mono hi ((integrable_const D).add hj) (fun x => by
    change F n x ≤ D + G n x
    exact sub_le_iff_le_add'.mp (le_max_left _ _))
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const D) hj,integral_const,smul_eq_mul] at hh
  exact hh.trans (add_le_add le_rfl h)

end UniqueCFT.Selection.Loop.Splice
end
