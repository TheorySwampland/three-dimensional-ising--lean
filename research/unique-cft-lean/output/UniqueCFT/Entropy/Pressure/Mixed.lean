module

public import UniqueCFT.Entropy.Pressure.Slope
public import UniqueCFT.Entropy.TubeConcavity
import Mathlib.Tactic.Linarith

/-!
# Recovering the pressure laws directly from finite differences

The mixed inequality gives decreasing increments on every ray and hence
the right slope. For the lower bound on the sum, hold one chord length
fixed while shrinking the other. Only ordinary ray continuity enters
that comparison, even if both slopes are infinite.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Set Filter Topology
open scoped ENNReal

structure Mixed (J : Profile → ℝ) : Prop where
  anti : ∀ {g h}, Direction g → Direction h → g ≤ h → J h ≤ J g
  continuous : ∀ {g f}, Direction g → Direction f →
    ContinuousOn (fun s : ℝ => J (g + s • f)) (Ici 0)
  loss_le : ∀ {g h f}, Direction g → Direction h → Direction f → g ≤ h →
    J h-J (h+f) ≤ J g-J (g+f)

namespace Mixed

variable {J : Profile → ℝ} {f g h : Profile} {s t : ℝ} (v : Mixed J)
include v

theorem concave_loss (hg : Direction g) (hf : Direction f) :
    ConcaveOn ℝ (Ici 0) (fun s : ℝ => J g-J (g+s • f)) := by
  apply Sweep.concaveOn_of_decreasing_increment
  · intro x hx
    exact sub_nonneg.mpr (v.anti hg (hg.add (hf.scale hx))
      (le_add_of_nonneg_right (hf.scale hx).nonneg))
  intro x u w hx hu hw
  have h := v.loss_le (hg.add (hf.scale hx)) ((hg.add (hf.scale hx)).add (hf.scale hu))
    (hf.scale hw) (le_add_of_nonneg_right (hf.scale hu).nonneg)
  simp only [add_smul, ← add_assoc]
  linarith only [h]

theorem antitone_rate (hg : Direction g) (hf : Direction f) (hs : 0 < s) (hst : s ≤ t) :
    secantRate J g f t ≤ secantRate J g f s := by
  have he := ConcaveArm.slope_le (v.concave_loss hg hf) (le_refl 0) hs
    (hs.trans_le hst) (le_refl 0) hst
  simp only [slope_def_field, zero_smul, add_zero, sub_self, sub_zero] at he
  exact ENNReal.ofReal_le_ofReal he

theorem variation : Variation J (first J) where
  anti := v.anti
  continuous := v.continuous
  limit {g f} hg hf := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      simp only [first, lt_iSup_iff] at hr
      obtain ⟨u,hu,he⟩ := hr
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht ht'
      exact he.trans_le (v.antitone_rate hg hf ht ht'.le)
    · intro r hr
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (le_first ht).trans_lt hr
  nested {g h f} hg hh hf hgh := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    have hm := div_le_div_of_nonneg_right (v.loss_le hg hh (hf.scale ht.le) hgh) ht.le
    exact (ENNReal.ofReal_le_ofReal hm).trans (le_first ht)

theorem right (hg : Direction g) (hf : Direction f) :
    Tendsto (fun t : ℝ => J (g+t • f)) (𝓝[>] 0) (𝓝 (J g)) := by
  have h := (v.continuous hg hf 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  simpa only [zero_smul, add_zero] using h

theorem fixed_limit (hg : Direction g) (hf : Direction f) (hh : Direction h) (hs : 0 < s) :
    Tendsto (fun t : ℝ => secantRate J (g+t • f) h s) (𝓝[>] 0)
      (𝓝 (secantRate J g h s)) := by
  have ht := ENNReal.tendsto_ofReal
    (((v.right hg hf).sub (v.right (hg.add (hh.scale hs.le)) hf)).div_const s)
  apply ht.congr
  intro t
  rw [secantRate, add_right_comm g (t • f)]

theorem superadd (hg : Direction g) (hf : Direction f) (hh : Direction h) :
    first J g f + first J g h ≤ first J g (f+h) := by
  apply le_of_tendsto ((tendsto_const_nhds (x := first J g f)).add (v.variation.limit hg hh))
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  apply le_of_tendsto_of_tendsto
    ((v.variation.limit hg hf).add (v.fixed_limit hg hf hh hs)) (v.variation.limit hg (hf.add hh))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hs)] with t ht hts
  change 0 < t at ht
  have hx := hg.add (hf.scale ht.le)
  refine (add_le_add le_rfl (v.antitone_rate hx hh ht hts.le)).trans ?_
  change secantRate J g f t + secantRate J (g+t • f) h t ≤ secantRate J g (f+h) t
  rw [secantRate, secantRate, secantRate, ← ENNReal.ofReal_add
    (v.variation.rate_nonneg hg hf ht.le) (v.variation.rate_nonneg hx hh ht.le),
    ← add_div, sub_add_sub_cancel, smul_add, ← add_assoc]

theorem regular : Regular J :=
  ⟨v.variation, fun hg hf hh =>
    le_antisymm (v.variation.subadd hg hf hh) (v.superadd hg hf hh)⟩

end Mixed
end UniqueCFT.Entropy.Pressure
end
