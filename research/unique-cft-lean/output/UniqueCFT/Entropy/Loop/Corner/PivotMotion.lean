module

public import UniqueCFT.Entropy.Loop.Corner.PivotHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The moving rounded graph is differentiable even at first contact
with either tangent ray. The velocity is strictly positive between
the pivots. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set Filter
open scoped Topology

variable {s T β x : ℝ}

private theorem pivot_slope {u v : ℝ} {f q : ℝ → ℝ} {W A : Set ℝ} (hw : W ∈ 𝓝 v)
    (ha : IsClosed A) (he : ∀ᶠ t in 𝓝 u, t ∈ A → f t = q t)
    (hd : u ∈ A → HasDerivAt q v u) :
    ∀ᶠ t in 𝓝[≠] u, t ∈ A → slope f u t ∈ W := by
  by_cases hu : u ∈ A
  · have hk := (hasDerivAt_iff_tendsto_slope.mp (hd hu)).eventually
      (eventually_mem_set.mpr hw)
    filter_upwards [hk,he.filter_mono nhdsWithin_le_nhds] with t ht ht' h
    rw [slope_def_field,ht' h,he.self_of_nhds hu,← slope_def_field]
    exact ht
  have hn : ∀ᶠ t in 𝓝 u, t ∉ A := ha.isOpen_compl.mem_nhds hu
  exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ h ht => (h ht).elim

theorem hasDerivAt_pivotHeight (hs : 0 ≤ s) (hb : β ∈ Icc 0 (π/2)) (T x : ℝ) :
    HasDerivAt (fun b => pivotHeight s T b x) (pivotSpeed s T β x) β := by
  have hc := pivot_cos_pos hb
  have hh : HasDerivAt (fun b : ℝ => b/2) (1/2) β := (hasDerivAt_id' β).div_const 2
  have ht := (Real.hasDerivAt_tan hc.ne').comp β hh
  change HasDerivAt (fun b : ℝ => tan (b/2)) (1/cos (β/2)^2 * (1/2)) β at ht
  have hh' : Continuous (fun b : ℝ => s * sin (b/2)) := by fun_prop
  let f := fun b => pivotHeight s T b x
  rw [hasDerivAt_iff_tendsto_slope]
  intro W hW
  have hl : ∀ᶠ b in 𝓝[≠] β, |x| ≤ s*sin (b/2) → slope f β b ∈ W := by
    refine pivot_slope (q := fun b => √(s^2-x^2) + tan (b/2)*T - s/cos (b/2))
      hW (isClosed_le continuous_const hh') (.of_forall fun b hx => ?_) ?_
    · exact congrArg (fun v => v + tan (b/2)*T - s/cos (b/2)) (profile_arc hx)
    intro h
    change |x| ≤ s*sin (β/2) at h
    rw [pivotSpeed,max_eq_right h]
    apply (((ht.mul_const T).const_add _).sub ((hasDerivAt_const β s).div hh.cos hc.ne')).congr_deriv
    field_simp
    ring
  have hr : ∀ᶠ b in 𝓝[≠] β, s*sin (b/2) ≤ |x| → slope f β b ∈ W := by
    refine pivot_slope (q := fun b => tan (b/2)*Pivot.room T x) hW
      (isClosed_le hh' continuous_const) ?_ ?_
    · have hn := hh.cos.continuousAt.eventually (lt_mem_nhds hc)
      exact hn.mono fun _ h hx => pivotHeight_ray hs h hx
    intro h
    change s*sin (β/2) ≤ |x| at h
    rw [pivotSpeed,max_eq_left h]
    apply (ht.mul_const (Pivot.room T x)).congr_deriv
    unfold Pivot.room
    ring
  change ∀ᶠ b in 𝓝[≠] β, slope f β b ∈ W
  filter_upwards [hl,hr] with b l r
  exact (le_total _ _).elim l r

theorem continuousOn_pivotHeight (hs : 0 ≤ s) (T x : ℝ) :
    ContinuousOn (fun b => pivotHeight s T b x) (Icc 0 (π/2)) :=
  fun _ hb => (hasDerivAt_pivotHeight hs hb T x).continuousAt.continuousWithinAt

theorem pivotSpeed_pos (hs : 0 ≤ s) (ht : s < T) (hb : β ∈ Icc 0 (π/2)) (hx : |x| < T) :
    0 < pivotSpeed s T β x :=
  div_pos (sub_pos.mpr (max_lt hx ((mul_le_of_le_one_right hs (sin_le_one _)).trans_lt ht)))
    (mul_pos two_pos (pow_pos (pivot_cos_pos hb) 2))

theorem strictMonoOn_pivotHeight (hs : 0 ≤ s) (ht : s < T) (hx : |x| < T) :
    StrictMonoOn (fun b => pivotHeight s T b x) (Icc 0 (π/2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_pivotHeight hs T x) ?_
  intro b hb
  rw [(hasDerivAt_pivotHeight hs (interior_subset hb) T x).deriv]
  exact pivotSpeed_pos hs ht (interior_subset hb) hx

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
