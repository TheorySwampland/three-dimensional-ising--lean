module

public import UniqueCFT.Entropy.Pulse.Reversal.Aperture
public import UniqueCFT.Entropy.Pulse.RailArm
import Mathlib.Tactic.Linarith

/-! An open neighborhood of the upper edge away from its endpoints.
The inward part lies in both endpoint arms, so the same local test
will serve in either orientation of the tube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

variable {p : Point}

def crossing (R h τ k : ℝ) (w : Path) :=
  outward R h τ k true w ∩ pathFrame h τ k true w '' outward R h τ k false w.reverse

def upperWindow (R h τ k : ℝ) (w : Path) : Set Point :=
  beyondRim R true ∩ ((pathFrame h τ k true w).symm ⁻¹' beyondRim R false) ∩
    {p : Point | -R < p.2.2} ∩
    {p : Point | ∀ a ∈ Icc 0 (duration h w), spacelike p (sweepPoint R h τ k true w a (-R))}

theorem open_upperWindow (R h τ k : ℝ) (w : Path) :
    IsOpen (upperWindow R h τ k w) := by
  refine IsOpen.inter (IsOpen.inter (IsOpen.inter (open_beyondRim R true)
    ((open_beyondRim R false).preimage (pathFrame h τ k true w).symm.continuous))
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))) ?_
  apply isOpen_spacelike_family isCompact_Icc
  unfold sweepPoint Geometry.Pulse.cap
  fun_prop

theorem reverse_tip (w : Path) (a : ℝ) (hu : u ∈ ({-R,R} : Set ℝ)) :
    (pathFrame h τ k true w).symm (sweepPoint R h τ k true w a u) =
      sweepPoint R h τ k false w.reverse (duration h w - a) u := by
  apply (pathFrame h τ k true w).injective
  rw [Homeomorph.apply_symm_apply,reverse_edge_point w hu,sub_sub_cancel]

theorem Speed.tip_window (s : Speed R h τ k) (ha : a ∈ Ioo 0 (duration h w)) :
    sweepPoint R h τ k true w a R ∈ upperWindow R h τ k w := by
  have hu : R ∈ Icc (-R) R := right_mem_Icc.mpr (neg_le_self s.radius.le)
  have hv : -R ∈ Icc (-R) R := left_mem_Icc.mpr (neg_le_self s.radius.le)
  have ha' : duration h w - a ∈ Ioo 0 (duration h w.reverse) := by
    rw [duration_reverse]
    exact ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩
  refine ⟨⟨⟨s.sweep_beyond true ha hu, ?_⟩, neg_lt_self s.radius⟩, ?_⟩
  · rw [mem_preimage,reverse_tip w a (Or.inr rfl)]
    exact s.sweep_beyond false ha' hu
  obtain ⟨f,hf⟩ := s.sweep_graph true w
  intro b hb
  apply f.separate (hf _ (Ioo_subset_Icc_self ha) _ hu) (hf b hb _ hv)
  intro he
  exact (neg_lt_self s.radius).ne' (congrArg (fun p : Point => p.2.2) he)

theorem Speed.crossing_of_window (s : Speed R h τ k)
    (hx : p ∈ upperWindow R h τ k w) (hu : p.2.2 < R)
    (ht : ∀ a, spacelike p (sweepPoint R h τ k true w a R)) :
    p ∈ crossing R h τ k w := by
  have hv : |p.2.2| < R := abs_lt.mpr ⟨hx.1.2,hu⟩
  have hl : lateral R h τ k true w p := by
    intro u hu a ha
    rcases hu with hu | hu
    · rw [show u = -R from hu]
      exact hx.2 a ha
    rw [show u = R from hu]
    exact ht a
  have hi := hx.1.1.1
  have he := hx.1.1.2
  refine ⟨s.outward_of_rims hv hi he hl, ⟨_,?_,(pathFrame h τ k true w).apply_symm_apply p⟩⟩
  refine s.outward_of_rims hv he ?_ (lateral_reverse hl)
  rw [pathFrame_left, Homeomorph.symm_symm, Homeomorph.apply_symm_apply]
  exact hi

end UniqueCFT.Entropy.Pulse
end
