module

public import UniqueCFT.Entropy.Transfer.Amplitude
public import UniqueCFT.Entropy.Transfer.Pattern
public import UniqueCFT.Entropy.StateMixing
import Mathlib.Tactic.Positivity

/-!
# A plane record truncated outside a buffer

The conditional odds of the matrix support and the omitted part of the
record control the squared error, uniformly in every alphabet size.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Transfer

open Mixing MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

variable {ι : Type*} [DecidableEq ι] {ν : ProbabilityMeasure (ι → Bool)}
    {U E F M : Finset ι} {δ : ℝ} (B : Matrix (Pattern U) (Pattern U) ℝ)
    (hd : Disjoint E F) (he : E ∪ F = M)

theorem pinned_odds_action {z : Pattern E} (w : Pattern F)
    (h : CrossRatioBound (pinnedTable ν U F z) (1 + δ))
    (i j : Pattern U) :
    pinnedTable ν U F z i w * pair ν U E j z ≤
      (1 + δ) * (pinnedTable ν U F z j w * pair ν U E i z) := by
  have hw := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h i j w v)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at hw
  have hs (u : Pattern U) : ∑ v : Pattern F, pinnedTable ν U F z u v = pair ν U E u z :=
    sum_inter_cylinder ν F ((measurableSet_cylinder u).inter (measurableSet_cylinder z))
  rw [hs, hs, mul_comm (pair ν U E i z)] at hw
  exact hw

theorem insertion_family {K : ℝ} (A : Pattern M → Matrix (Pattern U) (Pattern U) ℝ)
    (hA : ∀ m, ‖A m‖ ≤ K) (hp : ∀ u m, 0 < pair ν U M u m)
    (hq : ∀ u z, 0 < pair ν U E u z) (hδ : 0 ≤ δ)
    (h : ∀ z : Pattern E, CrossRatioBound (pinnedTable ν U F z) (1 + δ)) :
    ∑ m, ∑ u, pair ν U M u m *
      (vacuumAction (A m) (fun i => pair ν U M i m) u -
        vacuumAction (A m) (fun i => pair ν U E i ((split hd he) m).1) u) ^ 2 ≤
      (2 * δ * K) ^ 2 := by
  have hone : ∑ m, ∑ u, pair ν U M u m = 1 := Finset.sum_comm.trans (sum_pair ν U M)
  refine le_trans ?_ (mul_one ((2 * δ * K) ^ 2)).le
  rw [← hone, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => le_trans (vacuumAction_odds (A m) (fun i => hp i m)
    (fun i => hq i ((split hd he) m).1) hδ ?_) ?_
  · intro i j
    have hm (u : Pattern U) : pair ν U M u m =
        pinnedTable ν U F ((split hd he) m).1 u ((split hd he) m).2 := by
      rw [pair, pinnedTable, Set.inter_assoc, ← cylinder_split_symm hd he,
        Prod.mk.eta, Equiv.symm_apply_apply]
    rw [hm, hm]
    exact pinned_odds_action _ (h _) i j
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hA m) (by positivity)) 2)
    (Finset.sum_nonneg fun _ _ => measureReal_nonneg)

theorem insertion_column (hp : ∀ u m, 0 < pair ν U M u m)
    (hq : ∀ u z, 0 < pair ν U E u z) (hδ : 0 ≤ δ)
    (h : ∀ z : Pattern E, CrossRatioBound (pinnedTable ν U F z) (1 + δ)) :
    ∑ m, ∑ u, pair ν U M u m *
      (vacuumAction B (fun i => pair ν U M i m) u -
        vacuumAction B (fun i => pair ν U E i ((split hd he) m).1) u) ^ 2 ≤
      (2 * δ * ‖B‖) ^ 2 :=
  insertion_family hd he (fun _ => B) (fun _ => le_rfl) hp hq hδ h

end UniqueCFT.Entropy.Transfer
end
