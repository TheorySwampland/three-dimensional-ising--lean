module

public import UniqueCFT.Entropy.TubeConcavity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The asymptotic rate of a nonnegative concave entropy on a half-line.
All finite secants dominate this rate, including those based far out. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Filter Set
open scoped Topology

/-- Entropy per unit length in the long-arm limit. -/
def rate (f : ℝ → ℝ) : ℝ := sInf ((fun x => f x / x) '' Ioi 0)

variable {f : ℝ → ℝ} {p a b u : ℝ}

theorem rate_nonneg (hp : ∀ x, 0 ≤ x → 0 ≤ f x) : 0 ≤ rate f := by
  apply le_csInf ((nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact div_nonneg (hp x (le_of_lt hx)) (le_of_lt hx)

theorem rate_le_ratio (hp : ∀ x, 0 ≤ x → 0 ≤ f x) (ha : 0 < a) :
    rate f ≤ f a / a := by
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ ha)
  rintro _ ⟨x,hx,rfl⟩
  exact div_nonneg (hp x (le_of_lt hx)) (le_of_lt hx)

theorem ratio_antitone (hf : ConcaveOn ℝ (Ici 0) f) (hp : 0 ≤ f 0) :
    AntitoneOn (fun x => f x / x) (Ioi 0) := by
  intro x hx y hy hxy
  have hs := hf.antitoneOn_slope_gt (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    ⟨(le_of_lt hx),hx⟩ ⟨(le_of_lt hy),hy⟩ hxy
  simp only [slope_def_field, sub_zero, sub_div] at hs
  linarith [div_le_div_of_nonneg_left hp (show 0 < x from hx) hxy]

/-- Dividing by the length and sending it to infinity realizes the infimum. -/
theorem tendsto_rate (hf : ConcaveOn ℝ (Ici 0) f) (hp : ∀ x, 0 ≤ x → 0 ≤ f x) :
    Tendsto (fun x => f x / x) atTop (𝓝 (rate f)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact ha.trans_le (rate_le_ratio hp hx)
  · intro b hb
    obtain ⟨_,⟨x,hx,rfl⟩,hxb⟩ := exists_lt_of_csInf_lt
      ((nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty).image (fun x => f x / x)) hb
    filter_upwards [eventually_ge_atTop x] with y hy
    exact (ratio_antitone hf (hp _ le_rfl) hx ((show 0 < x from hx).trans_le hy) hy).trans_lt hxb

/-- For each fixed basepoint the secant has the same limit. -/
theorem tendsto_slope_atTop (ht : Tendsto (fun x => f x / x) atTop (𝓝 p)) (a : ℝ) :
    Tendsto (slope f a) atTop (𝓝 p) := by
  have h₁ : Tendsto (fun x : ℝ => f a / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun x : ℝ => a / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (ht.sub h₁).div ((tendsto_const_nhds (x := (1 : ℝ))).sub h₂) (by simp)
  rw [sub_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Pi.div_apply, slope_def_field, ← sub_div, show 1 - a / x = (x - a) / x by
    rw [sub_div, div_self hx.ne']]
  field_simp

/-- A finite secant dominates the rate, without a differentiability assumption. -/
theorem le_slope_of_tendsto (hf : ConcaveOn ℝ (Ici 0) f)
    (ht : Tendsto (fun x => f x / x) atTop (𝓝 p)) (ha : 0 ≤ a) (hab : a < b) :
    p ≤ slope f a b := by
  apply le_of_tendsto (tendsto_slope_atTop ht a)
  filter_upwards [eventually_ge_atTop b] with x hx
  exact ConcaveArm.slope_le hf ha hab (hab.trans_le hx) le_rfl hx

/-- Any fixed length incurs asymptotically exactly the linear rate when
attached to a very long arm. -/
theorem tendsto_cost_increment (hf : ConcaveOn ℝ (Ici 0) f)
    (ht : Tendsto (fun x => f x / x) atTop (𝓝 p)) (hu : 0 ≤ u) :
    Tendsto (fun x => f (x + u) - f x) atTop (𝓝 (u * p)) := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp
  have hs : Tendsto (fun x => slope f x (x + u)) atTop (𝓝 p) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_slope_atTop ht 0) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact le_slope_of_tendsto hf ht hx (by linarith)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact ConcaveArm.slope_le hf le_rfl hx (by linarith) hx.le (by linarith)
  convert! hs.const_mul u using 1
  ext x
  rw [slope_def_field, add_sub_cancel_left, mul_div_cancel₀ _ hu'.ne']

end UniqueCFT.Entropy.Sweep
end
