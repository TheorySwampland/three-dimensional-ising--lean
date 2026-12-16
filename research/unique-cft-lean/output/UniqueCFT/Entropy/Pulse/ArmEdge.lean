module

public import UniqueCFT.Geometry.Pulse.RailPiece
public import UniqueCFT.Entropy.Pulse.Variation.Station

/-! The two outer arms of a marked word in the original disk coordinates.
Their lateral boundaries use the new rails only over the unchanged
intervals. No extension of either boundary beyond its endpoints enters
the causal criterion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R L h τ k : ℝ}

def leftArmPiece (h τ k : ℝ) (l : Path) (i : Rails (2*R) L) : RailPiece R where
  left := rim R false
  right := fun u => transport h τ k l (rim R false u)
  edge := fun j x => R - (if j then i.g else i.k) x

def rightArmPiece (h τ k : ℝ) (d : Path) (i : Rails (2*R) L) : RailPiece R where
  left := fun u => transport h τ k d (rim R true u)
  right := cap R true L 0 0
  edge := fun j x => R - (if j then i.g else i.k) x

theorem leftArmPiece_regular (h τ k : ℝ) (l : Path) (i : Rails (2*R) L) :
    (leftArmPiece h τ k l i).Regular := by
  refine ⟨?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · change Continuous (rim R false)
    unfold rim
    fun_prop
  · simp only [leftArmPiece,transport,move,rim]
    fun_prop
  intro j
  cases j
  · exact continuous_const.sub i.k_cont
  · exact continuous_const.sub i.g_cont

theorem rightArmPiece_regular (h τ k : ℝ) (d : Path) (i : Rails (2*R) L) :
    (rightArmPiece h τ k d i).Regular := by
  refine ⟨?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · simp only [rightArmPiece,transport,move,rim]
    fun_prop
  · change Continuous (cap R true L 0 0)
    unfold cap
    fun_prop
  intro j
  cases j
  · exact continuous_const.sub i.k_cont
  · exact continuous_const.sub i.g_cont

variable {s : Speed R h τ k} {l p r : Path}
    {i : Rails (2*R) (duration h (l++p++r))} {f : Slice}

theorem StationGraph.left_border (hF : StationGraph s l p r i f) :
    (leftArmPiece h τ k l i).border ⊆ f.graph := by
  rintro _ ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|hz)
  · exact hF.left u hu
  · exact hF.start u hu
  obtain ⟨j,x,_,rfl⟩ := mem_iUnion.mp hz
  cases j
  · exact hF.lower x
  · exact hF.upper x

theorem StationGraph.right_border (hF : StationGraph s l p r i f) :
    (rightArmPiece h τ k (l++p) i).border ⊆ f.graph := by
  rintro _ ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|hz)
  · exact hF.finish u hu
  · exact hF.right u hu
  obtain ⟨j,x,_,rfl⟩ := mem_iUnion.mp hz
  cases j
  · exact hF.lower x
  · exact hF.upper x

theorem leftArmPiece_margin (h τ k : ℝ) (l : Path) (i : Rails (2*R) L) (x u : ℝ) :
    0 < (leftArmPiece h τ k l i).margin (x,u) ↔
      |u| < R ∧ -width R u < x ∧ x < duration h l + endBend h τ k l*u - width R u := by
  simp only [RailPiece.margin_pos,leftArmPiece,transport,move,rim,orient_false,
    sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

theorem rightArmPiece_margin (h τ k : ℝ) (d : Path) (i : Rails (2*R) L) (x u : ℝ) :
    0 < (rightArmPiece h τ k d i).margin (x,u) ↔
      |u| < R ∧ duration h d + endBend h τ k d*u + width R u < x ∧ x < L + width R u := by
  simp only [RailPiece.margin_pos,rightArmPiece,transport,move,rim,cap,orient_true,
    zero_mul,zero_add,add_assoc,add_comm,add_left_comm]

end UniqueCFT.Entropy.Pulse.Variation
end
