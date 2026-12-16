module

public import UniqueCFT.Entropy.Pulse.Variation.Place
public import UniqueCFT.Entropy.Pulse.ArmEdge
public import UniqueCFT.Geometry.Pulse.CappedEdge
public import UniqueCFT.Geometry.Pulse.RailChannel
import Mathlib.Tactic.Linarith

/-! The stationary and moving pieces are all in the same channel.
The projected margin of a causal contact with the common graph
does not meet either lateral seam. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R L h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {f : Shape}
    {i : Rails (2*R) (duration h (l++p++r))} {F : Slice}

def wholePiece (i : Rails (2*R) L) : RailPiece R where
  left := rim R false
  right := cap R true L 0 0
  edge j x := R - (if j then i.g else i.k) x

theorem wholePiece_regular (i : Rails (2*R) L) : (wholePiece i).Regular := by
  refine ⟨?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · change Continuous (rim R false)
    unfold rim
    fun_prop
  · change Continuous (cap R true L 0 0)
    unfold cap
    fun_prop
  · intro j
    cases j
    · exact continuous_const.sub i.k_cont
    · exact continuous_const.sub i.g_cont

theorem wholePiece_margin (i : Rails (2*R) L) {z : ℝ × ℝ} :
    0 < (wholePiece i).margin z ↔
      |z.2| < R ∧ -width R z.2 < z.1 ∧ z.1 < L + width R z.2 := by
  simp only [RailPiece.margin_pos,wholePiece,rim,cap,orient_false,orient_true,
    zero_mul,zero_add,add_comm]

theorem capped_wholePiece (hR : 0 < R) (i : Rails (2*R) L) :
    railFrame R '' i.capped ⊆ (wholePiece i).body := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(wholePiece_margin i).mpr (Rails.capped_margin hz),?_⟩
  rintro _ ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|he)
  · exact Rails.capped_left hR hz hu
  · exact Rails.capped_right hR hz hu
  obtain ⟨j,x,_,rfl⟩ := mem_iUnion.mp he
  rw [← spacelike_railFrame R,railFrame_twice]
  cases j
  · simpa [railFrame,RailPiece.side,wholePiece,two_mul] using i.test_lower hz.1 x
  · simpa [railFrame,RailPiece.side,wholePiece] using i.test_upper hz.1 x

namespace StationGraph

variable (hF : StationGraph s l p r i F)

include hF

theorem whole_border : (wholePiece i).border ⊆ F.graph := by
  rintro _ ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|he)
  · exact hF.left u hu
  · exact hF.right u hu
  obtain ⟨j,x,_,rfl⟩ := mem_iUnion.mp he
  cases j
  · exact hF.lower x
  · exact hF.upper x

theorem within_channel {a : RailPiece R} (ha : a.Regular) (hb : a.border ⊆ F.graph) :
    railFrame R '' a.body ⊆ i.channel := by
  apply i.subset_channel (isOpen_railFrame R ha.open_body)
  · rintro _ ⟨z,hz,rfl⟩
    have hu := abs_lt.mp (RailPiece.margin_pos.mp hz.1).1
    exact ⟨sub_pos.mpr hu.2,show R-z.2.2 < 2*R by linarith only [hu.1]⟩
  · rintro _ ⟨z,hz,rfl⟩ x
    rw [← spacelike_railFrame R,railFrame_twice]
    simp only [railFrame,sub_zero]
    by_contra hn
    exact (le_abs_self R).not_gt (RailPiece.margin_pos.mp
      (ha.causal hb hz (hF.upper x) hn)).1
  · rintro _ ⟨z,hz,rfl⟩ x
    rw [← spacelike_railFrame R,railFrame_twice]
    simp only [railFrame,show R - 2*R = -R by ring]
    by_contra hn
    have hv : |(-R)| < R := (RailPiece.margin_pos.mp
      (ha.causal hb hz (hF.lower x) hn)).1
    exact (le_abs_self R).not_gt (by rwa [abs_neg] at hv)

theorem left_channel : railFrame R '' (leftArmPiece h τ k l i).body ⊆ i.channel :=
  hF.within_channel (leftArmPiece_regular h τ k l i) hF.left_border

theorem right_channel : railFrame R '' (rightArmPiece h τ k (l++p) i).body ⊆ i.channel :=
  hF.within_channel (rightArmPiece_regular h τ k (l++p) i) hF.right_border

theorem middle_channel (ha : Placed s l p r f i) (hf : Outward s p f) :
    railFrame R '' (transport h τ k l '' (middlePiece R h τ k p f).body) ⊆ i.channel := by
  rw [place_body]
  exact hF.within_channel (ambient_regular _ _ _ _ _ hf.lip) (hF.ambient_border ha)

end StationGraph
end UniqueCFT.Entropy.Pulse.Variation
end
