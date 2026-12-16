module

public import UniqueCFT.Entropy.Splice.Reading
public import UniqueCFT.Entropy.Splice.TightCover
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Keeping the strict quadratic margin in both arms costs nothing
on the lattice. Only the circumference of the support disk has been
omitted from the charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric MeasureTheory Filter

variable {g : Bend} {V : Set ℂ} {r b L N : ℝ} {S : Finset Site → ℝ}

theorem Guard.wing_tight (h : Guard g r b) (hv : Window V) (hh : V ⊆ refuge g r b) :
    ∀ᶠ L in atTop, ∀ {S : Finset Site → ℝ}, Submodular S → TranslationInvariant S →
      ∀ {N : ℝ}, 0 < N → Curve.reading S N (g.filled r) g.active V ≤
        Curve.reading S N (ball 0 r) (tail g r b L) (head g r b) := by
  obtain ⟨R,hR⟩ := ((g.window_filled r).union hv).bounded.exists_norm_le
  filter_upwards [eventually_gt_atTop (R + ‖pole r‖)] with L hL S hs ht N hn
  have hw := compact_windows g h.reserve.pos b L
  have hg := hw.frame 1 (pole r)
  have hi := Curve.reading_frame ht hn 1 (pole r) hw.base_window hw.right_window hw.left_window
  have he : Curve.frame 1 (pole r) = (fun z => z-pole r) := by
    funext z
    simp [Curve.frame]
  have hc : (fun z => z-pole r) ⁻¹' ball 0 r = ball (pole r) r := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,sub_zero]
  rw [he,hc] at hg hi
  have ha {z : ℂ} (hz : z ∈ g.filled r ∪ V) (ht : z ∈ behind g r b) :
      z-pole r ∈ tail g r b L := by
    refine ⟨⟨ht.1.1,ht.1.2.1,?_,(norm_sub_le _ _).trans_lt
      ((add_le_add (hR _ hz) le_rfl).trans_lt hL)⟩,ht.2⟩
    simpa only [Complex.sub_re,pole,sub_zero] using ht.1.2.2
  rw [Curve.reading_symm S N (ball 0 r),← hi]
  refine redistribute hs hn g.window_active (g.window_filled r) hv hg.base_window
    hg.right_window hg.left_window (Y := sphere (pole r) r)
    ⟨isClosed_sphere.measurableSet,isBounded_sphere⟩ (volume.addHaar_sphere _ _)
    h.active_tight (fun _ hz => (hh hz).imp (ha (Or.inr hz)) id) subset_union_right ?_ hg.gap.symm
  intro z hz
  exact (h.plate_tight hz).imp (fun h₀ => h₀.imp (fun h₁ => h₁.imp id (ha (Or.inl hz))) id) id

end UniqueCFT.Entropy.Sweep.Splice
end
