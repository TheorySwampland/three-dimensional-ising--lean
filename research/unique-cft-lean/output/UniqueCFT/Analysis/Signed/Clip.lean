module

public import UniqueCFT.Analysis.Signed.Definition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Symmetric truncation of arbitrary local integrable observables.
The truncations are square integrable, keep their original locality and
are dominated by the original absolute value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Filter MeasureTheory
open scoped Topology

def clip (k : ℕ) (x : ℝ) := max (-(k : ℝ)) (min (k : ℝ) x)

theorem clip_bound (k : ℕ) (x : ℝ) : |clip k x| ≤ k :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg _)) (min_le_left _ _)⟩

theorem clip_abs (k : ℕ) (x : ℝ) : |clip k x| ≤ |x| := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  refine abs_le.mpr ⟨le_max_of_le_right (le_min ?_ (neg_abs_le _)), max_le ?_ ?_⟩
  · exact (neg_nonpos.mpr (abs_nonneg _)).trans hk
  · exact (neg_nonpos.mpr hk).trans (abs_nonneg _)
  · exact (min_le_right _ _).trans (le_abs_self _)

theorem tendsto_clip (x : ℝ) : Tendsto (fun k => clip k x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with k hk
  rw [clip, min_eq_right (abs_le.mp hk).2, max_eq_right (abs_le.mp hk).1]

variable {Ω : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} {F H : Ω → ℝ}

theorem Reading.abs (h : Reading P m F) : Reading P m (fun x => |F x|) :=
  ⟨continuous_abs.comp_aestronglyMeasurable h.measurable, h.integrable.abs⟩

theorem Reading.clipped (h : Reading P m F) (k : ℕ) : Reading P m (clip k ∘ F) := by
  have hc : Continuous (clip k) := by unfold clip; fun_prop
  refine ⟨hc.comp_aestronglyMeasurable h.measurable, h.integrable.mono
    (hc.comp_aestronglyMeasurable h.integrable.aestronglyMeasurable) ?_⟩
  exact Eventually.of_forall fun x => by simpa only [Function.comp_apply, Real.norm_eq_abs] using clip_abs k (F x)

theorem Reading.clip_two [IsFiniteMeasure P] (h : Reading P m F) (k : ℕ) :
    MemLp (clip k ∘ F) 2 P := by
  refine MemLp.of_bound (h.clipped k).integrable.aestronglyMeasurable (k : ℝ) ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact clip_bound _ _

theorem Reading.clip_le (h : Reading P m F) (k : ℕ) : size P (clip k ∘ F) ≤ size P F :=
  integral_mono (h.clipped k).integrable.abs h.integrable.abs fun _ => clip_abs _ _

theorem Reading.tendsto_mean (h : Reading P m F) :
    Tendsto (fun k => ∫ x, clip k (F x) ∂P) atTop (𝓝 (∫ x, F x ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun x => |F x|)
    (fun k => (h.clipped k).integrable.aestronglyMeasurable) h.integrable.abs
    (fun k => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact clip_abs _ _)
    (Eventually.of_forall fun x => tendsto_clip (F x))

theorem Reading.tendsto_size (h : Reading P m F) :
    Tendsto (fun k => size P (clip k ∘ F)) atTop (𝓝 (size P F)) :=
  tendsto_integral_of_dominated_convergence (fun x => |F x|)
    (fun k => (h.clipped k).integrable.abs.aestronglyMeasurable) h.integrable.abs
    (fun k => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact clip_abs _ _)
    (Eventually.of_forall fun x => (tendsto_clip (F x)).abs)

theorem Reading.tendsto_cov (hf : Reading P m F) (hh : Reading P n H)
    (hi : Integrable (fun x => F x * H x) P) :
    Tendsto (fun k => cov P (clip k ∘ F) (clip k ∘ H)) atTop (𝓝 (cov P F H)) := by
  refine Tendsto.sub ?_ (hf.tendsto_mean.mul hh.tendsto_mean)
  refine tendsto_integral_of_dominated_convergence (fun x => |F x * H x|) (fun k =>
    (hf.clipped k).integrable.aestronglyMeasurable.mul
      (hh.clipped k).integrable.aestronglyMeasurable) hi.abs ?_ ?_
  · intro k
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (clip_abs _ _) (clip_abs _ _) (abs_nonneg _) (abs_nonneg _)
  · exact Eventually.of_forall fun x => (tendsto_clip (F x)).mul (tendsto_clip (H x))

end UniqueCFT.Signed

end
