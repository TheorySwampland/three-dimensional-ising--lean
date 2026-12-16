module

public import UniqueCFT.Selection.Loop.RollEstimate
import Mathlib.Analysis.Real.Pi.Bounds

/-! Passing between the two finite endpoints. The full charges have
ordered limits on the same reconstructed plane. Shrinking the short
receiving charge selects one positive cutoff before the mesh limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.RollEstimate

open Real Set Filter
open scoped Topology

variable {A X Y : ℕ → ℝ} {B : ℕ → ℝ → ℝ} {Z : ℝ → ℕ → ℝ}
    {x y k s L κ h ε : ℝ} {z : ℝ → ℝ}

theorem combine (hh : 0 < h) (hε : 0 < ε) (hk : k ∈ Ioc 0 1)
    (hs : ∀ᶠ j in atTop, (1-κ/s)*(h/(1+h*L)*A j) ≤ X j + ε/4*h)
    (hr : ∀ u ∈ Ioc (0:ℝ) 1, ∀ d ∈ Ioc (0:ℝ) (k*u), ∀ j,
      Y j ≤ Z u j + h/(1-h*L)*B j d)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y)) (ho : x ≤ y)
    (hz : Tendsto z (𝓝[>] 0) (𝓝 0))
    (hZ : ∀ u ∈ Ioc (0:ℝ) 1, Tendsto (Z u) atTop (𝓝 (z u))) :
    ∃ d ∈ Ioc (0:ℝ) π, ∃ C : ℝ, ∀ᶠ j in atTop,
      (1-κ/s)*(h/(1+h*L)*A j) ≤ C ∧
      (1-κ/s)*(h/(1+h*L)*A j) ≤ h/(1-h*L)*B j d + ε*h := by
  have he : 0 < ε/4*h := by positivity
  obtain ⟨u,hu,hv⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioc 0 1 from Ioc_mem_nhdsGT one_pos).and
    (hz.eventually_lt_const he)).exists
  have hd := mul_pos hk.1 hu.1
  have hd' := (mul_le_of_le_one_right hk.1.le hu.2).trans hk.2
  refine ⟨k*u,⟨hd,by linarith only [hd',pi_gt_three]⟩, x+ε/4*h+ε/4*h,?_⟩
  filter_upwards [hs,hX.eventually_le_const (lt_add_of_pos_right x he),
    hY.eventually_const_le (sub_lt_self y he),(hZ u hu).eventually_le_const hv] with j ha hb hc ht
  exact ⟨ha.trans (add_le_add hb le_rfl),by
    linarith only [hr u hu _ ⟨hd,le_rfl⟩ j,ha,hb,hc,ht,ho]⟩

end UniqueCFT.Selection.Loop.RollEstimate
end
