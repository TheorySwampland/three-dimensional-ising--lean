module

public import UniqueCFT.Lattice.Transfer.FreeInsertion
public import UniqueCFT.Entropy.Transfer.RecordOdds
public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Lattice.Narrow.Metric
import UniqueCFT.Lattice.Strip.Window.OddsPlane
import Mathlib.Tactic.Positivity

/-!
# Removing the distant time-zero complement in the free-box insertion
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open Entropy Entropy.Transfer Mixing MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ} {U E F M : Finset PlaneSite} {δ a s D : ℝ}
    (B : Matrix (Pattern U) (Pattern U) ℝ)

theorem empty_prob (hk : (∅ : Finset PlaneSite) ⊆ planeBox n)
    (p : Pattern (∅ : Finset PlaneSite)) (m : Pattern M) (u : Pattern U) :
    boxProb hk p {σ | (readPlane n M σ, readPlane n U σ) = (m,u)} =
      pair (planeBoxLaw n) U M u m := by
  rw [← empty_table hk p p u m, planePinnedTable_weightSum, boxProb]
  have he : planeEvent n p ∩ {σ | (readPlane n M σ, readPlane n U σ) = (m,u)} =
      fullEvent n p u p m := by
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, fullEvent, Prod.mk.injEq]
    change (σ ∈ planeEvent n p ∧ σ ∈ planeEvent n m ∧ σ ∈ planeEvent n u) ↔
      (σ ∈ planeEvent n p ∧ (σ ∈ planeEvent n u ∧ σ ∈ planeEvent n p) ∧ σ ∈ planeEvent n m)
    tauto
  rw [he]

theorem free_average_record (f : Pattern M → Pattern U → ℝ) :
    DSS.average (boxJ n) 0 (fun σ => f (readPlane n M σ) (readPlane n U σ)) =
      ∑ m, ∑ u, pair (planeBoxLaw n) U M u m * f m u := by
  let p : Pattern (∅ : Finset PlaneSite) := fun _ => false
  rw [← empty_average (Finset.empty_subset _) p]
  refine (boxAverage_read (Finset.empty_subset _) p
    (fun σ => (readPlane n M σ, readPlane n U σ))
    (fun i => f i.1 i.2)).trans ?_
  simp only [Fintype.sum_prod_type, empty_prob]

theorem pair_positive (hu : U ⊆ planeBox n) (hm : M ⊆ planeBox n) (hd : Disjoint U M)
    (u : Pattern U) (m : Pattern M) : 0 < pair (planeBoxLaw n) U M u m := by
  rw [pair, ← cylinder_split_symm hd rfl]
  exact planeBoxLaw_cylinder_pos (Finset.union_subset hu hm) _

theorem square_difference (hu : U ⊆ planeBox n) (hm : M ⊆ planeBox n) (hd : Disjoint U M)
    (hef : Disjoint E F) (he : E ∪ F = M) (hδ : 0 ≤ δ)
    (h : ∀ z : Pattern E, CrossRatioBound (pinnedTable (planeBoxLaw n) U F z) (1 + δ)) :
    DSS.average (boxJ n) 0 (fun σ =>
      (Transfer.insertAt (planeBoxLaw n) M B (planeBoxRead σ) -
        Transfer.insertAt (planeBoxLaw n) E B (planeBoxRead σ)) ^ 2) ≤
      (2 * δ * ‖B‖) ^ 2 := by
  have hi : E ⊆ M := he ▸ Finset.subset_union_left
  let p := pair (planeBoxLaw n) U M
  let q := pair (planeBoxLaw n) U E
  let f := fun (m : Pattern M) (u : Pattern U) =>
    (vacuumAction B (fun i => p i m) u -
      vacuumAction B (fun i => q i ((split hef he) m).1) u) ^ 2
  exact (free_average_record (n := n) f).trans_le
    (insertion_column B hef he (pair_positive hu hm hd)
      (pair_positive hu (hi.trans hm) (hd.mono_right hi)) hδ h)

theorem square_physical (q : Narrow.Power) (ha : 0 < a) (has : a ≤ s) (hD : 0 < D)
    (hsmall : 3 * (q.b : ℝ) * s ≤ D)
    (hu : U ⊆ planeBox n) (he : E ⊆ planeBox n \ U)
    (hs : ∀ i ∈ U, ∀ j ∈ U, a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * s)
    (ht : ∀ i ∈ U, ∀ j ∈ (planeBox n \ U) \ E,
      D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) :
    DSS.average (boxJ n) 0 (fun σ =>
      (Transfer.insertAt (planeBoxLaw n) (planeBox n \ U) B (planeBoxRead σ) -
        Transfer.insertAt (planeBoxLaw n) E B (planeBoxRead σ)) ^ 2) ≤
      (2 * (q.C * (3 * s / D) ^ q.α) * ‖B‖) ^ 2 := by
  have hC := q.hC
  have hs' := ha.trans_le has
  have hf : ((planeBox n \ U) \ E) ⊆ planeBox n := Finset.sdiff_subset.trans Finset.sdiff_subset
  refine square_difference B hu Finset.sdiff_subset Finset.disjoint_sdiff
    Finset.disjoint_sdiff (Finset.union_sdiff_of_subset he) (by positivity) ?_
  intro z
  apply StripWindow.Likelihood.odds_planeBox hu (he.trans Finset.sdiff_subset) hf z
  apply q.physical ha has hD hsmall
  · intro i hi j hj
    obtain ⟨u, hu'⟩ := (mem_planeBlock_iff hu i).mp hi
    obtain ⟨v, hv'⟩ := (mem_planeBlock_iff hu j).mp hj
    rw [← hu', ← hv']
    exact hs _ u.prop _ v.prop
  intro i hi j hj
  obtain ⟨u, hu'⟩ := (mem_planeBlock_iff hu i).mp hi
  obtain ⟨v, hv'⟩ := (mem_planeBlock_iff hf j).mp hj
  rw [← hu', ← hv']
  exact ht _ u.prop _ v.prop

end UniqueCFT.Record
end
