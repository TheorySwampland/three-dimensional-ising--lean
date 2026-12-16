module

public import UniqueCFT.Entropy.Inner.Saturation.Probe
import Mathlib.Tactic.Linarith

/-! Two nonnegative parts of a conserved mean. With almost everywhere
lower bounds on each part, equality for the total implies strong L¹
convergence of the parts and of their sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Filter
open scoped Topology ENNReal

theorem gap_tendsto_of_liminf {f : ℕ → ℝ} {x : ℝ} (hn : ∀ j, 0 ≤ f j)
    (h : ENNReal.ofReal x ≤ liminf (fun j => ENNReal.ofReal (f j)) atTop) :
    Tendsto (fun j => max (x - f j) 0) atTop (𝓝 0) := by
  refine gap_tendsto_of_lower (.of_forall hn) ?_
  intro y hy hyx
  have ht := ((ENNReal.ofReal_lt_ofReal_iff (hy.trans hyx)).mpr hyx).trans_le h
  filter_upwards [eventually_lt_of_lt_liminf ht] with j hj
  have h' := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top).mp hj
  rwa [ENNReal.toReal_ofReal hy.le] at h'

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : ℕ → X → ℝ} {a b : ℝ}

theorem integrated_gap (hi : ∀ j, Integrable (f j) μ) (hn : ∀ j x, 0 ≤ f j x)
    (ha : 0 ≤ a)
    (hl : ∀ᵐ x ∂μ, ENNReal.ofReal a ≤ liminf (fun j => ENNReal.ofReal (f j x)) atTop) :
    Tendsto (fun j => ∫ x, max (a - f j x) 0 ∂μ) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun j x => max (a - f j x) 0) (f := fun _ => 0) (fun _ => a)
    (fun j => ((integrable_const _ |>.sub (hi j)).pos_part).aestronglyMeasurable)
    (integrable_const _) (fun j => .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (hn j x)) ha)
    (hl.mono fun x hx => gap_tendsto_of_liminf (fun j => hn j x) hx)
  simpa only [integral_zero] using ht

private theorem abs_deficit (a x : ℝ) :
    |x-a| = x-a + 2 * max (a-x) 0 := by
  rcases le_total a x with hx|hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr hx),mul_zero,add_zero]
  · rw [abs_of_nonpos (sub_nonpos.mpr hx),max_eq_left (sub_nonneg.mpr hx)]
    ring

theorem integral_abs_deficit {u : X → ℝ} (hi : Integrable u μ) (a : ℝ) :
    (∫ x, |u x - a| ∂μ) = (∫ x, u x ∂μ) - a + 2 * ∫ x, max (a-u x) 0 ∂μ := by
  have hu : Integrable (fun x => u x - a) μ := hi.sub (integrable_const a)
  have hp : Integrable (fun x => max (a-u x) 0) μ := ((integrable_const a).sub hi).pos_part
  simp_rw [abs_deficit]
  rw [integral_add hu (hp.const_mul 2),
    integral_sub hi (integrable_const _),integral_const_mul]
  simp

/-- Strong convergence of the first part and the total. The two error
terms add exactly, even without an integrable majorant for the total. -/
theorem conserve (hi : ∀ j, Integrable (f j) μ) (hj : ∀ j, Integrable (g j) μ)
    (hn : ∀ j x, 0 ≤ f j x) (hm : ∀ j x, 0 ≤ g j x)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : ∀ᵐ x ∂μ, ENNReal.ofReal a ≤ liminf (fun j => ENNReal.ofReal (f j x)) atTop ∧
      ENNReal.ofReal b ≤ liminf (fun j => ENNReal.ofReal (g j x)) atTop)
    (ht : Tendsto (fun j => ∫ x, f j x + g j x ∂μ) atTop (𝓝 (a+b))) :
    Tendsto (fun j => ∫ x, |f j x - a| + |g j x - b| ∂μ) atTop (𝓝 0) := by
  have hf := integrated_gap hi hn ha (hl.mono fun _ h => h.1)
  have hg := integrated_gap hj hm hb (hl.mono fun _ h => h.2)
  have he := (ht.sub_const (a+b)).add ((hf.add hg).const_mul 2)
  rw [sub_self,add_zero,mul_zero,add_zero] at he
  refine he.congr fun j => ?_
  have h₁ : Integrable (fun x => |f j x - a|) μ := ((hi j).sub (integrable_const a)).abs
  have h₂ : Integrable (fun x => |g j x - b|) μ := ((hj j).sub (integrable_const b)).abs
  rw [integral_add h₁ h₂,
    integral_abs_deficit (hi j),integral_abs_deficit (hj j),integral_add (hi j) (hj j)]
  ring

theorem conserve_part (hi : ∀ j, Integrable (f j) μ) (hj : ∀ j, Integrable (g j) μ)
    (ht : Tendsto (fun j => ∫ x, |f j x - a| + |g j x - b| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, |f j x - a| ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  intro j
  have h := ((hi j).sub (integrable_const a)).abs
  exact integral_mono h (h.add ((hj j).sub (integrable_const b)).abs)
    (fun _ => le_add_of_nonneg_right (abs_nonneg _))

theorem conserve_total (hi : ∀ j, Integrable (f j) μ) (hj : ∀ j, Integrable (g j) μ)
    (ht : Tendsto (fun j => ∫ x, |f j x - a| + |g j x - b| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, |f j x + g j x - (a+b)| ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  intro j
  apply integral_mono (((hi j).add (hj j)).sub (integrable_const _)).abs
    (((hi j).sub (integrable_const a)).abs.add ((hj j).sub (integrable_const b)).abs)
  intro x
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [show f j x + g j x - (a+b) = (f j x - a) + (g j x - b) by ring]
  exact abs_add_le _ _

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
