module

public import UniqueCFT.Entropy.Pulse.TiltLocal
import Mathlib.Tactic.Linarith

/-!
# Rejoining from the horizontal annular split property

The vertical panel below the first seam lies in the opposite inward
wedge by the separation margin. Repair inside this wedge therefore
gives the rejoining identity using only one horizontal split property
and the usual motions of the system.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

theorem panel_below (s : Rails a L) (x y : ℝ) (hy : y ≤ s.g x) :
    (0,x,y) ∈ s.lowerInterior := by
  change shiftRail a (0,x,y) ∈ opposite s.k
  refine mem_opposite_of_spacelike s.k_cont s.k_out (sub_neg.mpr s.pos) ?_
  intro z
  obtain ⟨δ,hδ,he⟩ := s.gap
  have hu := mul_pos s.pos (hδ.trans_le (he x z))
  rw [mul_add,mul_div_cancel₀ _ s.pos.ne'] at hu
  simp only [spacelike,shiftRail,sub_zero]
  linarith only [hu,mul_le_mul_of_nonneg_left hy s.pos.le]

theorem rejoin_of_plane (D : CutData S) (hp : Propagates S.net)
    (hh : HorizontalRemoval S.net) (hsp : TypeI.AnnularSplit (planeNet S.net))
    {i j : Rails.GuardedPair a L} (hij : i ≤ j) :
    ∃ T, Apart T (S.net.alg j.val.upper) ∧
      join T (S.net.alg j.val.upper) = (S.net.alg i.val.lower).commutant := by
  refine hp.rejoin_of_compact D hh ?_ hij
  intro s hs
  have hf : ∀ y, y ∉ Icc 0 L → s.g y = 0 :=
    fun y hy => s.g_out y fun hx => hy (Ioo_subset_Icc_self hx)
  have ho : IsOpen s.lowerInterior :=
    (isOpen_opposite _).preimage (continuous_shiftRail _)
  exact ⟨0,L,hf,repair_panel D hp hh hsp hs hf ho (fun x _ => panel_below s x)
    (S.net.mono (inter_subset_left.trans subset_union_right))
    (S.net.mono subset_union_left)⟩

end UniqueCFT.Entropy.Pulse
end
