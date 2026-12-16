module

public import UniqueCFT.Entropy.Repair.FreeFront
public import UniqueCFT.Entropy.Repair.FreeBack
public import UniqueCFT.Entropy.Repair.FreeWindow
import Mathlib.Tactic.Linarith

/-! Exact coverage of unused physical sites in both tangent
frames. No comparison of lattice samples under a fractional map
is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc
open Geometry.Collar.Chart Geometry.RepairRadius
open BackPlace (anchor radius Controls)

variable {g : Bend} {β b ρ : ℝ} {z u v : ℂ}

theorem cover (h : Controls g β b ρ) (hw : g.X ≤ 1024*g.d)
    (hd : 64*g.X^2 ≤ ρ*g.d) :
    free g ρ ⊆ (refuge g (small (1/1000)) (bentWidth (1/1000) b) ∩ ball 0 10) ∪
      (back (anchor g)) ⁻¹' (wake (radius g ρ) b ∪ Inward.rim (radius g ρ)) := by
  intro z hz
  rcases (free_far h hz).eq_or_lt with he|he
  · exact .inr (.inr he.symm)
  rcases le_or_gt (radius g ρ/3) ‖back (anchor g) z‖ with ht|ht
  · exact .inr (.inl (distant h he ht))
  have hs := near_small h ht
  obtain ⟨hu,hz'⟩ := near_pull hs
  rw [← hz'] at hz he ht
  have hg := common_guard h hw hd
  have hn := near_rev h hu ht
  have hr := free_rev (unbent_free h hz)
  rcases le_or_gt (g.rev (unbend z)).re 0 with hl|hl
  · refine .inr (.inl ?_)
    rw [← hz']
    exact on_back h hg hr hl he (near_relates g hu)
  have hx : (unbend z).re ≤ 0 := le_of_not_gt fun hh => hg.no_center hr hn
    ⟨hl,sub_lt_self g.X hh⟩
  exact .inl ⟨hz' ▸ on_first h hg hz hx hu hn,mem_ball_zero_iff.mpr (hs.trans_lt (by norm_num))⟩

theorem back_rest (h : Controls g β b ρ) (hw : g.X ≤ 1024*g.d)
    (hd : 64*g.X^2 ≤ ρ*g.d) :
    back (anchor g) '' (free g ρ \ keep g b ρ) ⊆
      wake (radius g ρ) b ∪ Inward.rim (radius g ρ) := by
  rintro _ ⟨z,hz,rfl⟩
  exact (cover h hw hd hz.1).resolve_left (fun hu => hz.2 ⟨hz.1,hu⟩)

end UniqueCFT.Entropy.Repair.Warp
end

