module

public import UniqueCFT.Lattice.Loop.ContactReverseInset
public import UniqueCFT.Model.Loop.Outer

/-! In the second cut every disk with either or both of its retained
rectangular arms is outer regular on the actual limiting plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {r : ℝ}

theorem windows (m L ρ r : ℝ) (o b : Bool) :
    Windows (base m L ρ r o b) (piece m L ρ r o b false) (piece m L ρ r o b true) := by
  have h₁ (i) := (filled_bounded m L ρ r o b i).subset
    (subset_union_right.trans (to_filled (m := m) (L := L) (ρ := ρ) (r := r)
      (o := o) (b := b) (i := i)))
  have h₂ (i) : Disjoint (base m L ρ r o b) (piece m L ρ r o b i) :=
    disjoint_left.mpr fun _ hz hw => (mem_base.mp hz).not_ge hw.2.2.2.le
  exact ⟨base_open _ _ _ _ _ _,piece_open _ _ _ _ _ _ _,piece_open _ _ _ _ _ _ _,
    by rw [base_eq]; exact isBounded_ball,h₁ false,h₁ true,h₂ false,h₂ true,
    disjoint_left.mpr fun _ hz hw => piece_gap hz hw⟩

theorem regular_unions (h : FixedArmLimit hμ hR α t) (m L ρ : ℝ) (o b : Bool) (hr : 0 < r) :
    RegularUnions (planeNet (completedGround hμ hR).net) (base m L ρ r o b)
      (piece m L ρ r o b false) (piece m L ρ r o b true) := by
  have hw := windows m L ρ r o b
  have hn : (base m L ρ r o b).Nonempty := by rw [base_eq]; exact nonempty_ball.mpr hr
  have hf (i : Bool) := h.outer_inset (filled_open m L ρ r o b i)
    (filled_bounded m L ρ r o b i) (hn.mono subset_union_left) (filled_inset m L ρ o b i hr)
  have hs := rim_cover m L ρ r o
  refine ⟨?_,GNS.outer_fill (hf false) (hw.base.union hw.left) to_filled
      (hs.mono fun _ hz => filled_diff hz.1 hz.2),
    GNS.outer_fill (hf true) (hw.base.union hw.right) to_filled
      (hs.mono fun _ hz => filled_diff hz.1 hz.2),?_⟩
  · apply h.outer_inset hw.base hw.base_bound hn (c := center m L ρ r o b)
    rw [base_eq]
    exact Inset.disk hr
  have hf' := h.outer_inset ((hf false).opened.union (hf true).opened)
    ((hf false).bounded.union (hf true).bounded)
    ((hf false).inhabited.mono subset_union_left)
    (inset_union (filled_inset m L ρ o b false hr) (filled_inset m L ρ o b true hr))
  refine GNS.outer_fill hf' ((hw.base.union hw.left).union hw.right)
    (union_subset_union to_filled (subset_union_right.trans to_filled)) (hs.mono ?_)
  intro z hz
  rcases hz.1 with hl|hr
  · exact filled_diff hl (fun h => hz.2 (Or.inl h))
  exact filled_diff hr (fun h => hz.2 (h.imp Or.inl id))

end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
