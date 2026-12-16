module

public import UniqueCFT.Lattice.Report.Automatic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select a fixed finite calibration box for a prescribed relative
accuracy, before choosing the block width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Protocol

open QFTModel.Ising3D Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {r δ : ℝ}

theorem eventually_tight (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) (hδ : 0 < δ) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ᶠ n : ℕ in atTop, ∃ _ : P.Certified d n,
      ∀ s, ∀ W : Allowed P s, ∀ b, |W.automatic d n b / W.referenceGain n - 1| ≤ δ := by
  obtain ⟨ε,he,hready⟩ := P.eventually_ready
  let η := min δ (min ε (1/2))
  have hη : 0 < η := by unfold η; positivity
  have hu : η ≤ min ε (1/2) := min_le_right _ _
  obtain ⟨d,hD,hbox⟩ := P.box_calibration hr hf hη
  obtain ⟨c,C,hc,hC,hb⟩ := P.reference_bounds
  refine ⟨d,hD,?_⟩
  filter_upwards [hready,hbox,hb] with n hn h hbound
  have hm (s) (W : Allowed P s) (a : P.menu.A) :
      |W.automatic d n a / W.referenceGain n - 1| ≤ η := by
    obtain ⟨hp,hh⟩ := h s W _ W.limit (fun _ => a) (fun _ => a)
    unfold Allowed.automatic Allowed.data
    rw [GainData.at_entry _ _ _ _ _ hp]
    exact hh
  refine ⟨⟨ε,hn,c/2,2*C,by positivity,by positivity,?_,?_,?_⟩,
    fun s W b => (hm s W b).trans (min_le_left _ _)⟩
  · exact fun s W a => (h s W _ W.limit (fun _ => a) (fun _ => a)).1
  · exact fun s W b => (hm s W b).trans (hu.trans (min_le_left _ _))
  intro s W a
  have hx := abs_le.mp ((hm s W a).trans (hu.trans (min_le_right _ _)))
  have hp := hn.positive s W
  have hl := (le_div_iff₀ hp).mp
    (show 1/2 ≤ W.automatic d n a / W.referenceGain n by linarith only [hx.1])
  have ht := (div_le_iff₀ hp).mp
    (show W.automatic d n a / W.referenceGain n ≤ 2 by linarith only [hx.2])
  exact ⟨by linarith only [hl,(hbound s W).1],by linarith only [ht,(hbound s W).2]⟩

end UniqueCFT.Report.Protocol
end
