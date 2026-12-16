module

public import UniqueCFT.Model.Loop.Separated
public import UniqueCFT.Lattice.Curve.RegionGroup

/-! The four pair limits used to put the finite group of contacts back
together. Duality is requested only for a base and the three unions
with its wings. No disjoint wing alone has to satisfy duality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Sweep.Curve GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real

structure Entropy.Sweep.Curve.ExactUnions {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Set ℂ → VonNeumannAlgebra H) (B U V : Set ℂ) : Prop where
  base : Exact M B
  left : Exact M (B ∪ U)
  right : Exact M (B ∪ V)
  full : Exact M (B ∪ U ∪ V)

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {B U V A X Y P : Set ℂ} {g : Gate}
    (h : FixedArmLimit hμ hR α t)

include h

theorem cross_terms (hw : Windows B U V) (hw' : Windows A X Y)
    (hd : Disjoint (closure (B ∪ U ∪ V)) (closure (A ∪ X ∪ Y)))
    (he : ExactUnions (planeNet (completedGround hμ hR).net) B U V)
    (he' : ExactUnions (planeNet (completedGround hμ hR).net) A X Y) :
    CrossTerms (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V A X Y := by
  have hb : B ⊆ B ∪ U ∪ V := subset_union_left.trans subset_union_left
  have ha : A ⊆ A ∪ X ∪ Y := subset_union_left.trans subset_union_left
  have hv : B ∪ V ⊆ B ∪ U ∪ V := union_subset_union subset_union_left Subset.rfl
  have hy : A ∪ Y ⊆ A ∪ X ∪ Y := union_subset_union subset_union_left Subset.rfl
  constructor
  · exact h.pair_limit hw.base hw.base_bound hw'.base hw'.base_bound
      (hd.mono (closure_mono hb) (closure_mono ha)) he.base he'.base
  · exact h.pair_limit (hw.base.union hw.left) (hw.base_bound.union hw.left_bound)
      (hw'.base.union hw'.left) (hw'.base_bound.union hw'.left_bound)
      (hd.mono (closure_mono subset_union_left) (closure_mono subset_union_left)) he.left he'.left
  · exact h.pair_limit (hw.base.union hw.right) (hw.base_bound.union hw.right_bound)
      (hw'.base.union hw'.right) (hw'.base_bound.union hw'.right_bound)
      (hd.mono (closure_mono hv) (closure_mono hy)) he.right he'.right
  exact h.pair_limit ((hw.base.union hw.left).union hw.right)
    ((hw.base_bound.union hw.left_bound).union hw.right_bound)
    ((hw'.base.union hw'.left).union hw'.right)
    ((hw'.base_bound.union hw'.left_bound).union hw'.right_bound) hd he.full he'.full

theorem group_transfer (hg : g.Cuts P) (hs : Narrow.CurveCover g.seam)
    (hw : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k))
    (ht : ∀ k < g.count, Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (g.base k) (g.piece false k) (g.piece true k))
    (he : ∀ k < g.count, 0 < k → ExactUnions (planeNet (completedGround hμ hR).net)
      (g.base k) (g.piece false k) (g.piece true k))
    (hp : ∀ k < g.count, 0 < k → ExactUnions (planeNet (completedGround hμ hR).net)
      (collect g.base k) (collect (g.piece false) k) (collect (g.piece true) k)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) g.joint (g.ends false) (g.ends true) := by
  have hd := hg.group_gap hs hw
  refine Transfers.collect (GNS.vacuum_information R).unit (GNS.completed_local hμ hR)
    (GNS.completed_cover hμ hR 1) h.pairs hw ht hd ?_
  intro k hk hk'
  exact h.cross_terms (hw k hk) (hg.collected_windows hs hw hk.le) (hd k hk)
    (he k hk hk') (hp k hk hk')

end FixedArmLimit
end UniqueCFT
end
