module

public import UniqueCFT.Entropy.Repair.BentWindow
public import UniqueCFT.Entropy.Repair.BackFill
public import UniqueCFT.Entropy.Splice.Inward.Sample
import Mathlib.Tactic.Linarith

/-! The reversed contact is charged in a fixed physical frame.
The discarded part of the lattice is outside a common cutoff.
Changing the tangent frame increases the requisite radius by at
most a fixed additive constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc
open BackPlace (anchor radius Controls)

variable {g : Bend} {β b ρ N L₀ L d : ℝ} {V : Set ℂ} {S : Finset Site → ℝ}

theorem last_place (h : Controls g β b ρ) (hd : 0 < d) (hs : d ≤ g.d/100)
    (hf : V ⊆ free g ρ)
    (ho : back (anchor g) '' V ⊆ wake (radius g ρ) b ∪ Inward.rim (radius g ρ)) :
    Inward.Place (radius g ρ) b 10000 d (BackPlace.active g)
      (BackPlace.plate g ρ) (back (anchor g) '' V) := by
  apply h.place hd hs ho
  rw [← last_back]
  refine disjoint_left.mpr ?_
  rintro _ ⟨w,hw,rfl⟩ ⟨z,hz,he⟩
  exact hf hw (.inr ((back_isometry (anchor g)).injective he ▸ hz))

theorem last_range (h : Controls g β b ρ) (hl : 0 < L₀) (hv : V ⊆ ball 0 L₀)
    (hL : L₀+10 ≤ L) :
    ∀ z ∈ BackPlace.plate g ρ ∪ (back (anchor g) '' V), ‖z-pole (radius g ρ)‖ < L := by
  rw [← last_back,← image_union]
  rintro _ ⟨w,hw,rfl⟩
  have hh : ‖w‖ < L₀+4 := by
    rcases hw with hw|hw
    · linarith only [mem_ball_zero_iff.mp (last_bound h hw),hl]
    linarith only [mem_ball_zero_iff.mp (hv hw)]
  have hy : (anchor g).im < 0 := neg_neg_of_pos g.high
  have hu : ‖back (anchor g) w‖ < L₀+7 := by
    rw [back,norm_mul,Circle.norm_coe,one_mul]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith only [hh,Splice.Bent.size hy]
  have hp : ‖pole (radius g ρ)‖ ≤ radius g ρ :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp only [pole,abs_zero,zero_add,abs_neg,abs_of_pos h.radius_pos,le_refl])
  exact (norm_sub_le _ _).trans_lt (by linarith only [hu,hp,h.radius_bounds.2,hL])

theorem last_le (h : Controls g β b ρ) (hd : 0 < d) (hs : d ≤ g.d/100)
    (hv : Window V) (hf : V ⊆ free g ρ)
    (ho : back (anchor g) '' V ⊆ wake (radius g ρ) b ∪ Inward.rim (radius g ρ))
    (hl : 0 < L₀) (hu : V ⊆ ball 0 L₀) (hL : L₀+10 ≤ L)
    (hm : Submodular S) (ht : TranslationInvariant S) (hn : 0 < N) :
    Curve.reading S N (last g ρ) (active g) V ≤
      Curve.reading S N (Inward.ground (radius g ρ) b 10000 d L)
        (Inward.right (radius g ρ) b 10000 d) (Inward.left (radius g ρ) b 10000 d L) := by
  have ha := back_window (anchor g) (active_window g)
  have hb := back_window (anchor g) (last_window h)
  rw [active_back] at ha
  rw [last_back] at hb
  rw [last_reading h ht hn hv]
  exact (last_place h hd hs hf ho).reading_of_bound ha hb (back_window _ hv)
    (last_range h hl hu hL) hm hn

end UniqueCFT.Entropy.Repair.Warp
end
