module

public import UniqueCFT.Entropy.Loop.Fillet.Curve
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! At a moving seam the adjacent formulas agree to first order.
The differentiability argument uses three closed parameter sets
and imposes no convention for the seam itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real Filter
open scoped Topology

private theorem branch {f q : ℝ → ℝ} {t v : ℝ} {A W : Set ℝ} (hA : IsClosed A)
    (hw : W ∈ 𝓝 v) (he : ∀ᶠ y in 𝓝 t, y ∈ A → f y = q y)
    (hd : t ∈ A → HasDerivAt q v t) :
    ∀ᶠ y in 𝓝[≠] t, y ∈ A → slope f t y ∈ W := by
  by_cases ht : t ∈ A
  · have ht' := he.self_of_nhds ht
    have hq := (hasDerivAt_iff_tendsto_slope.mp (hd ht)).eventually
      (eventually_mem_set.mpr hw)
    filter_upwards [hq, he.filter_mono nhdsWithin_le_nhds] with y hy hy' ha
    rw [slope_def_field,hy' ha,ht',← slope_def_field]
    exact hy
  have hh : ∀ᶠ y in 𝓝 t, y ∉ A := hA.isOpen_compl.mem_nhds ht
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with y hy ha
  exact (hy ha).elim

theorem height_curve {s β : ℝ → ℝ} {t ds dβ u : ℝ}
    (hS : Continuous s) (hB : Continuous β)
    (hs : HasDerivAt s ds t) (hb : HasDerivAt β dβ t)
    (hp : 0 < s t) (hu : 0 < u) (ha : β t ∈ Ioc 0 (1/2)) (x : ℝ) :
    HasDerivAt (fun y => height (s y) u (β y) x)
      (ds * velS (s t) u (β t) x + dβ * velB (s t) u (β t) x) t := by
  let y := fun i => coord (s i) u (β i) x
  let f := fun i => height (s i) u (β i) x
  have hy : Continuous y := by unfold y coord; fun_prop
  have hc : Continuous (fun i => s i * sin (β i)) := by fun_prop
  have h₀ := hS.continuousAt.eventually (lt_mem_nhds hp)
  have h₁ := hB.continuousAt.eventually
    (Ioo_mem_nhds ha.1 (show β t < π/2 by linarith only [ha.2,two_le_pi]))
  have hm := Ioc_subset_Icc_self ha
  rw [hasDerivAt_iff_tendsto_slope]
  intro W hW
  have hl : ∀ᶠ i in 𝓝[≠] t, y i ≤ 0 → slope f t i ∈ W := by
    refine branch (q := fun i => depth (s i) u (β i)) (isClosed_le hy continuous_const)
      hW (.of_forall fun i hi => ?_) ?_
    · exact height_left (by change x+(s i+u)*sin (β i) ≤ 0 at hi; linarith only [hi])
    intro ht
    have hx : x ≤ -((s t+u)*sin (β t)) := by
      change x+(s t+u)*sin (β t) ≤ 0 at ht
      linarith only [ht]
    rw [velS_left hp hx,velB_left hp hx]
    exact depth_deriv hs hb u
  have hr : ∀ᶠ i in 𝓝[≠] t, s i * sin (β i) ≤ y i → slope f t i ∈ W := by
    refine branch (q := fun _ => fixedHeight u x) (isClosed_le hc hy) hW ?_ ?_
    · filter_upwards [h₀,h₁] with i hi hj hk
      change s i * sin (β i) ≤ x+(s i+u)*sin (β i) at hk
      exact height_right hi hu (Ioo_subset_Icc_self hj) (by linarith only [hk])
    intro ht
    have hx : -(u*sin (β t)) ≤ x := by
      change s t * sin (β t) ≤ x+(s t+u)*sin (β t) at ht
      linarith only [ht]
    rw [velS_right hp hm hx,velB_right hp hm hx,mul_zero,mul_zero,add_zero]
    exact hasDerivAt_const _ _
  have hi : ∀ᶠ i in 𝓝[≠] t, y i ∈ Icc 0 (s i * sin (β i)) → slope f t i ∈ W := by
    refine branch (q := fun i => arcHeight (s i) u (β i) x)
      ((isClosed_le continuous_const hy).inter (isClosed_le hy hc)) hW ?_ ?_
    · exact h₀.mono fun _ hi hx => height_middle hi hx
    exact arc_deriv hs hb hp hm
  change ∀ᶠ i in 𝓝[≠] t, slope f t i ∈ W
  filter_upwards [hl,hi,hr] with i l m r
  rcases le_total (y i) 0 with h|h
  · exact l h
  rcases le_total (y i) (s i * sin (β i)) with k|k
  · exact m ⟨h,k⟩
  · exact r k

variable {s u β : ℝ}

theorem height_deriv_s (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2)) (x : ℝ) :
    HasDerivAt (fun a => height a u β x) (velS s u β x) s := by
  simpa only [id_eq,one_mul,zero_mul,add_zero] using
    height_curve continuous_id continuous_const (hasDerivAt_id s) (hasDerivAt_const s β)
      hs hu hb x

theorem height_deriv_b (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2)) (x : ℝ) :
    HasDerivAt (fun a => height s u a x) (velB s u β x) β := by
  simpa only [id_eq,one_mul,zero_mul,zero_add] using
    height_curve continuous_const continuous_id (hasDerivAt_const β s) (hasDerivAt_id β)
      hs hu hb x

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
