module

public import UniqueCFT.Lattice.Loop.ContactReverseGate
public import UniqueCFT.Lattice.Loop.ContactPrice
public import UniqueCFT.Lattice.Curve.Regular

/-! A concave crossing at the inner rim is reversed once. Two disks
of the same smaller radius then finish the decomposition, with a
cost independent of the orientation and the original circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve

variable {allowed : ℝ → Prop} {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
  {m L ρ r : ℝ} {o b : Bool}

namespace Reverse

theorem frames (m L ρ r : ℝ) (o b : Bool) :
    ∃ (θ : Circle) (d : ℂ), base m L ρ r o b = frame θ d ⁻¹' ball 0 r ∧
      ((piece m L ρ r o b false ⊆ frame θ d ⁻¹' leftArm r (3*r) ∧
        piece m L ρ r o b true ⊆ frame θ d ⁻¹' rightArm r (3*r)) ∨
        (piece m L ρ r o b true ⊆ frame θ d ⁻¹' leftArm r (3*r) ∧
        piece m L ρ r o b false ⊆ frame θ d ⁻¹' rightArm r (3*r))) := by
  refine ⟨rayFrame m (face o b),Complex.mk 0 (level L ρ b-r),rfl,?_⟩
  have hl := piece_subset (m := m) (L := L) (ρ := ρ) (r := r) (o := o) (b := b) (i := false)
  have hr := piece_subset (m := m) (L := L) (ρ := ρ) (r := r) (o := o) (b := b) (i := true)
  cases he : face o b
  · right
    simpa only [outerPiece,outerFrame,he,ite_true,ite_false,Bool.false_eq_true,
      mul_comm r 3] using And.intro hr hl
  left
  simpa only [outerPiece,outerFrame,he,ite_true,ite_false,Bool.true_eq_false,
    mul_comm r 3] using And.intro hl hr

theorem terminal (hr : 0 < r) (ha : allowed r) :
    Bridge allowed 1 ∅ (base m L ρ r o b) (piece m L ρ r o b false) (piece m L ρ r o b true) := by
  obtain ⟨θ,d,hb,⟨hl,hv⟩|⟨hl,hv⟩⟩ := frames m L ρ r o b
  · exact .terminal θ d hr ha hb hl hv
  exact .swap (.terminal θ d hr ha hb hl hv)

theorem regular (hr : 0 < r) (ha : allowed r) :
    RegularBridge allowed admit (base m L ρ r o b)
      (piece m L ρ r o b false) (piece m L ρ r o b true) := by
  obtain ⟨θ,d,hb,⟨hl,hv⟩|⟨hl,hv⟩⟩ := frames m L ρ r o b
  · exact .terminal θ d hr ha hb hl hv
  exact .swap (.terminal θ d hr ha hb hl hv)

end Reverse

open Reverse

theorem inner_bridge (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0 < ρ) (hs : 200*ρ ≤ 1/32)
    (hr : 0 < r) (ht : 200*r ≤ ρ) (ha : allowed r) (o : Bool) :
    Bridge allowed (portPrice r) ∅ (innerBase m L ρ o)
      (innerPiece m L ρ o false) (innerPiece m L ρ o true) := by
  have s : Size L ρ r := ⟨hL,hρ,hs,hr,ht⟩
  have hv := s.valid m o
  refine .reverse (inner_disjoint _ _ _ _ _) (inner_disjoint _ _ _ _ _)
    (inner_gap _ _ _ _) (s.whole_cover m o) ?_
  rw [← portPrice_eq (ρ₂ := r) (s.line m o).gate rfl rfl rfl]
  exact .split (s.line m o).gate hv.cuts hv.opens (rim_cover _ _ _ _ _)
    fun k _ => terminal (b := tag k) hr ha

theorem inner_regular (s : Size L ρ r) (ha : allowed r) (o : Bool)
    (had : admit (s.line m o).gate (outside m L ρ o)
      (innerPiece m L ρ o false) (innerPiece m L ρ o true)) :
    RegularBridge allowed admit (innerBase m L ρ o)
      (innerPiece m L ρ o false) (innerPiece m L ρ o true) := by
  have hv := s.valid m o
  refine .turn (inner_disjoint _ _ _ _ _) (inner_disjoint _ _ _ _ _) (inner_gap _ _ _ _)
    (s.whole_cover m o) ?_
  exact .split (s.line m o).gate hv.cuts hv.opens (rim_cover _ _ _ _ _)
    (s.regions m o) had fun k _ => regular (b := tag k) s.rad ha

end UniqueCFT.Entropy.Sweep.ArcLoop
end
