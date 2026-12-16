module

public import UniqueCFT.Lattice.Loop.ContactTightInset
public import UniqueCFT.Model.Loop.Outer
import Mathlib.Tactic.Linarith

/-! The common contraction center gives outer regularity for all
four combinations at the concave crossing, after removal of the
vertical join lines. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve Pulse GNS.Spectrum Tight Reverse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {m L ρ r : ℝ}

theorem Tight.middle_base (s : Size L ρ r) (m : ℝ) (o : Bool) :
    middle m L ρ o ∈ innerBase m L ρ o := by
  have hx : side m (middle m L ρ o) = 0 := by
    simp only [side,middle,LinearIsometryEquiv.apply_symm_apply]
  have hy : height m o (middle m L ρ o) = L+ρ := by
    rw [height,← radial_eq,middle,LinearIsometryEquiv.apply_symm_apply]
    cases o <;> simp [orient]
  rw [innerBase,mem_ofPred_eq,hx,hy,abs_zero,add_sub_cancel_left,abs_of_pos s.pos]
  refine ⟨half_pos s.pos,by linarith only [s.pos],?_,?_⟩
  · have hp : 0 < L := by linarith only [s.range.1]
    linarith only [mul_pos hp s.pos,sq_pos_of_pos s.pos]
  linarith only [sq_pos_of_pos s.pos]

theorem tight_windows (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0 < ρ) (hs : 200*ρ ≤ 1/32)
    (o : Bool) : Windows (innerBase m L ρ o) (tightPiece m L ρ o false)
      (tightPiece m L ρ o true) :=
  ⟨base_inner_open _ _ _ _,tightPiece_open _ _ _ _ _,tightPiece_open _ _ _ _ _,
    innerBase_bounded hL hρ hs o,tightPiece_bounded hL hρ hs o false,
    tightPiece_bounded hL hρ hs o true,
    (inner_disjoint _ _ _ _ _).symm.mono_right (tight_sub _ _ _ _ _),
    (inner_disjoint _ _ _ _ _).symm.mono_right (tight_sub _ _ _ _ _),
    (inner_gap _ _ _ _).mono (tight_sub _ _ _ _ _) (tight_sub _ _ _ _ _)⟩

theorem Tight.outer (h : FixedArmLimit hμ hR α t) (s : Size L ρ r)
    (m : ℝ) (o : Bool) (A : Set Bool) :
    OuterRegular (planeNet (completedGround hμ hR).net) (raw m L ρ o A) := by
  have hb : Bornology.IsBounded (shape m L ρ o A) :=
    isBounded_iff_forall_norm_le.mpr ⟨20,fun _ hz => s.in_bound (shape_box s.pos hz)⟩
  have hn : (shape m L ρ o A).Nonempty := ⟨_,base_shape s.pos (middle_base s m o)⟩
  exact GNS.outer_fill (h.outer_inset (shape_open m L ρ o A) hb hn (shape_inset s m o A))
    (raw_open m L ρ o A) (raw_shape s.pos) (shape_diff s m o A)

theorem tight_regular_unions (h : FixedArmLimit hμ hR α t)
    (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0 < ρ) (hs : 200*ρ ≤ 1/32)
    (o : Bool) : RegularUnions (planeNet (completedGround hμ hR).net)
      (innerBase m L ρ o) (tightPiece m L ρ o false) (tightPiece m L ρ o true) := by
  have ho := Tight.outer h (provisional hL hρ hs) m o
  constructor
  · simpa [raw] using ho ∅
  · simpa [raw] using ho {false}
  · simpa [raw] using ho {true}
  have hu : (⋃ i, tightPiece m L ρ o i) = tightPiece m L ρ o false ∪ tightPiece m L ρ o true := by
    ext z
    simp only [mem_iUnion,mem_union,Bool.exists_bool]
  simpa [raw,union_assoc,hu] using ho {false,true}

end UniqueCFT.Entropy.Sweep.ArcLoop
end
