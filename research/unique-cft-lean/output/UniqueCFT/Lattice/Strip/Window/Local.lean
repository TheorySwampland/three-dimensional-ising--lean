module

public import UniqueCFT.Lattice.Strip.Window.Overwrite

/-! Exact locality for updates on a common finite spin volume. Each
operator uses the critical field only for the conditional probability
on its own sites and reference ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D

namespace Patch

variable {U : Finset PlaneSite} (s t : Patch U) (ν : CriticalState)

/-- The part of the spin plane read by the update. -/
def support : Finset PlaneSite := s.sites ∪ s.ring

/-- A single actual update in counting coordinates. -/
def generator : Generator (Pattern U) := Update.conditional s.divide (s.prob ν)

theorem commute (hd : Disjoint s.support t.support) :
    Commute (s.generator ν).matrix (t.generator ν).matrix := by
  have h₁ : Disjoint s.sites t.sites :=
    hd.mono Finset.subset_union_left Finset.subset_union_left
  have h₂ : Disjoint s.ring t.sites :=
    hd.mono Finset.subset_union_right Finset.subset_union_left
  have h₃ : Disjoint t.ring s.sites :=
    hd.symm.mono Finset.subset_union_right Finset.subset_union_left
  exact Update.conditional_commute s.divide (s.prob ν) t.divide (t.prob ν)
    (fun d i => (s.prob_pos ν d i).le) (s.sum_prob ν)
    (fun d i => (t.prob_pos ν d i).le) (t.sum_prob ν)
    (s.stable t h₁ h₂ ν) (t.stable s h₁.symm h₃ ν) (s.write_commute t h₁)

/-- A multiplier may depend on the reference ring as long as it does
not read any site being updated. -/
theorem commute_diagonal {V : Finset PlaneSite} (h : V ⊆ U) (hd : Disjoint V s.sites)
    (g : Pattern V → ℝ) :
    Commute (s.generator ν).matrix (Matrix.diagonal fun x => g (Mutual.subsetSplit h x).1) :=
  Update.conditional_diagonal s.divide (s.prob ν)
    (fun d i => (s.prob_pos ν d i).le) (s.sum_prob ν) _
    (fun x i => congrArg g (s.write_pattern h hd x i))

end Patch

end UniqueCFT.StripWindow
end
