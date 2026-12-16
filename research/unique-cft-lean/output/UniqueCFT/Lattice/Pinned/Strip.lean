module

public import UniqueCFT.Lattice.Pinned.Sweep
public import UniqueCFT.Entropy.Strip.Rate
import Mathlib.Tactic.Linarith

/-! Strip estimates from the actual finite Gibbs boxes.

The limiting inequalities are obtained one sample at a time. Averaging
afterwards avoids any uniform lower bound on the box size over an
unbounded family of observation frames. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Partition
open Entropy.Sweep Filter MeasureTheory QFTModel.Ising3D

variable {C d₀ D L w : ℝ}

/-- The two strips occupy (0,L) × (-D,0) and (0,L) × (w,w+D). -/
theorem planeStripMI_le (ν : CriticalState) (hd₀ : 0 < d₀) (h : PlaneRectangleDomination C d₀)
    (hD : 0 < D) (hL : 0 < L) (hw : d₀ ≤ w) :
    stripMI (planeEntropy ν) D L w ≤ C * (1 + max L D / w) := by
  have ha := window_band (-D) 0 L
  have hb := window_band w (w + D) L
  have hw' := hd₀.trans_le hw
  refine sweep_average_difference_le _ ha hb (ha.union hb) fun ω => ?_
  rw [sites_union ha.bounded hb.bounded]
  have hd : Disjoint (sites ω (band (-D) 0 L)) (sites ω (band w (w + D) L)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (mem_sites ha.bounded).mp hi
    have hj' := (mem_sites hb.bounded).mp hj
    exact (lt_asymm hi'.2.1 (hw'.trans hj'.1))
  have hh := h ω 0 (-D) L D w hL.le hD.le (hL.trans_le (le_max_left _ _)) hw' hw
  have hP : ∀ i ∈ sites ω (band (-D) 0 L), InRectangle 0 (-D) L D (position ω i) := by
    intro i hi
    obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := (mem_sites ha.bounded).mp hi
    exact ⟨hi₃.le, by linarith, hi₁.le, by linarith⟩
  have hQ : ∀ i ∈ sites ω (band w (w + D) L), Outside 0 (-D) L D w (position ω i) := by
    intro i hi
    have hw'' := ((mem_sites hb.bounded).mp hi).1
    exact Or.inr (Or.inr (Or.inr (by linarith)))
  simpa only [cmi, Finset.union_empty, Finset.empty_union, planeEntropy_empty, sub_zero] using
    planeCmi_rectangle_le ν hh hd hP hQ

theorem planeSeparatedStrips (ν : CriticalState) (hd₀ : 0 < d₀)
    (h : PlaneRectangleDomination C d₀) :
    SeparatedStrips (planeEntropy ν) C d₀ := by
  intro D w L hw hD hL
  have hp := (hd₀.trans_le hw).trans_le hD
  simpa only [max_eq_left hL] using planeStripMI_le ν hd₀ h hp (hp.trans_le hL) hw

/-- The inner rectangle (D,L-D) × (0,w) is separated by D from the
complement of (0,L) × (-D,w+D), including its four corner sectors. -/
theorem planeBufferedExterior (ν : CriticalState) (hC : 0 ≤ C) (hd₀ : 0 < d₀)
    (h : PlaneRectangleDomination C d₀) :
    BufferedExterior (planeEntropy ν) C d₀ := by
  intro D w L hD hw hl hwL
  have hd := hd₀.trans_le hD
  have ha := window_innerBand hd.le w L
  have hk := window_band (-D) (w + D) L
  have hh := max_le (sub_le_self L (show 0 ≤ 2 * D by linarith)) hwL
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hh hd.le)) hC)
  refine sweep_average_difference_le _ ha hk (hk.sdiff ha) fun ω => ?_
  rw [sites_sdiff hk.bounded ha.bounded]
  have hp := sites_mono hk.bounded ((innerBand_subset hd.le w L).trans (gap_in_band hd.le w L)) ω
  have hr := h ω D 0 (L - 2 * D) w D (sub_nonneg.mpr hl) hw.le
    (hw.trans_le (le_max_right _ _)) hd hD
  apply planeExterior_rectangle_le ν hr hp
  · intro i hi
    obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := (mem_sites ha.bounded).mp hi
    exact ⟨hi₃.le, by linarith, hi₁.le, by linarith⟩
  intro i hi
  by_contra hn
  simp only [Outside, not_or, not_le] at hn
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hn
  exact hi ((mem_sites hk.bounded).mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)

end UniqueCFT
end
