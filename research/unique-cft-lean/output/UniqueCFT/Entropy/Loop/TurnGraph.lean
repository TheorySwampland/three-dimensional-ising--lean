module

public import UniqueCFT.Entropy.Loop.TorqueLift
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The joint shoulder is a horizontal graph, with no ties along its
height parameter except at a negligible family of rows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real Filter MeasureTheory

def curve (R β r γ y : ℝ) :=
  if y < 0 then -abscissa R β (-y) else abscissa r γ y

theorem curve_measurable (R β r γ : ℝ) : Measurable (curve R β r γ) :=
  Measurable.ite (measurableSet_lt measurable_id' measurable_const)
    (measurable_abscissa measurable_const measurable_const measurable_id'.neg).neg
    (measurable_abscissa measurable_const measurable_const measurable_id')

theorem abscissa_bounded (s β : ℝ) : Flux.locallyBounded (abscissa s β) := by
  intro Y
  let g (y : ℝ) := √(y*(2*s-y))
  let h (y : ℝ) := tangent (2*s-y) (tan (β/2)) y
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h tangent; fun_prop
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := -Y) (b := Y)).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -Y) (b := Y)).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨|A|+|B|+1,by positivity,fun y hy => ?_⟩
  have hz := Ioo_subset_Icc_self (abs_lt.mp hy)
  have h₁ := (hA y hz).trans (le_abs_self A)
  have h₂ := (hB y hz).trans (le_abs_self B)
  rw [Real.norm_eq_abs] at h₁ h₂
  rw [abscissa,reach]
  split
  · exact h₁.trans_lt (by linarith only [abs_nonneg B])
  exact h₂.trans_lt (by linarith only [abs_nonneg A])

theorem curve_bounded (R β r γ : ℝ) : Flux.locallyBounded (curve R β r γ) := by
  intro Y
  obtain ⟨A,hA,h₁⟩ := abscissa_bounded R β Y
  obtain ⟨B,hB,h₂⟩ := abscissa_bounded r γ Y
  refine ⟨max A B,lt_max_of_lt_left hA,fun y hy => ?_⟩
  rw [curve]
  split
  · rw [abs_neg]
    exact (h₁ _ (by rw [abs_neg]; exact hy)).trans_le (le_max_left _ _)
  exact (h₂ y hy).trans_le (le_max_right _ _)

theorem curve_regular {R β r γ : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hβ : β ∈ Ioc 0 (1/2)) (hγ : γ ∈ Ioc 0 (1/2)) :
    ∀ᵐ y, Flux.regular (curve R β r γ) y := by
  filter_upwards [volume.ae_ne (-R),volume.ae_ne r] with y hy hy'
  let z := Complex.mk (curve R β r γ y) y
  have hl := ae_avoid_edge (z := z) hR hβ.1 (by linarith only [hβ.2,two_le_pi])
    (d := -1) (.inr rfl) (by simpa only [z,neg_one_mul] using hy)
  have hu := ae_avoid_edge (z := z) hr hγ.1 (by linarith only [hγ.2,two_le_pi])
    (d := 1) (.inl rfl) (by simpa only [z,one_mul] using hy')
  filter_upwards [hl,hu,ae_avoid_line z 0 1 0 (.inr one_ne_zero)] with v hv hw hh i hi
  let w := z + rotation v (embed i)
  have hn : w.im ≠ 0 := by simpa only [zero_mul,one_mul,zero_add] using hh i hi
  change curve R β r γ w.im ≠ w.re
  rw [curve]
  rcases hn.lt_or_gt with h|h
  · rw [ite_eq_left h]
    have hh' : -w.re ≠ abscissa R β (-w.im) := by
      simpa only [neg_one_mul] using hv i hi (by rw [neg_one_mul]; exact neg_pos.mpr h)
    exact fun he => hh' (by rw [←he,neg_neg])
  rw [ite_eq_right h.not_gt]
  have hh' : w.re ≠ abscissa r γ w.im := by
    simpa only [one_mul] using hw i hi (by rw [one_mul]; exact h)
  exact hh'.symm

end UniqueCFT.Entropy.Sweep.Shoulder
end
