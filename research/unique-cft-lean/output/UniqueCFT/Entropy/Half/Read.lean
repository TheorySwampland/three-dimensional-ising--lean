module

public import UniqueCFT.Entropy.Half.Guard
public import UniqueCFT.Entropy.Pinned.Profile
import Mathlib.Tactic.Ring

/-! The unmeasured part of a wing can be paid for by its site count.
All larger pieces are charged to the disk estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Finset Partition MeasureTheory

variable {ι : Type*} [DecidableEq ι] {U Z A B : Finset ι} {S : Finset ι → Finset ι → ℝ}

theorem info_twice (h : Law U S) (hz : Z ⊆ U) (ha : A ⊆ U \ Z) (hb : B ⊆ U \ Z)
    (hd : Disjoint A B) : info S Z A B ≤ 2 * S Z A := by
  have hc := (h.submodular Z hz).cmi_mono (B := ∅) (Subset.refl A)
    (subset_sdiff.mpr ⟨hb,hd.symm⟩) disjoint_sdiff_self_right
  have he := h.pure _ hz A _ disjoint_sdiff_self_right (union_sdiff_of_subset ha)
  have hu := h.pure _ hz (U \ Z) ∅ (by simp) (by simp)
  refine hc.trans ?_
  rw [cmi, union_empty, empty_union, union_sdiff_of_subset ha, ← he, hu, h.empty Z hz]
  exact le_of_eq (by ring)

theorem profile_le (ν : ProbabilityMeasure (ι → Bool)) (ha : A ⊆ U \ Z) :
    Pinned.profile ν U Z A ≤ A.card * Real.log 2 := by
  rw [Pinned.profile_of_subset ν ha]
  calc
    _ ≤ ∑ p : Pattern Z, weight ν p * (A.card * Real.log 2) := by
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg ν p)
      have h := entropy_le_log_card (reduction_posSemidef (PinnedLaw ν p) A ((U \ Z) \ A))
        (reduction_trace (PinnedLaw ν p) A ((U \ Z) \ A))
      simpa only [finiteEntropy, Pattern, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h
    _ = _ := by rw [← Finset.sum_mul, sum_weight, one_mul]

theorem remaining_le (ν : ProbabilityMeasure (ι → Bool)) (hz : Z ⊆ U) (ha : A ⊆ U)
    (hb : B ⊆ U) (hd : Disjoint A B) :
    remaining (Pinned.profile ν U) A B Z ≤ 2 * ((A \ Z).card * Real.log 2) := by
  have ha' : A \ Z ⊆ U \ Z := sdiff_subset_sdiff_left Z ha
  have hb' : B \ Z ⊆ U \ Z := sdiff_subset_sdiff_left Z hb
  exact (info_twice (Pinned.law ν U) hz ha' hb' (hd.mono sdiff_subset sdiff_subset)).trans
    (mul_le_mul_of_nonneg_left (profile_le ν ha') two_pos.le)

variable {p : ι → ℂ} {J : Finset Disk} {e d : ℝ}

theorem read_cover (ν : ProbabilityMeasure (ι → Bool))
    (h : DiskBudget U (Pinned.profile ν U) p e d) (hd : 0 ≤ d)
    (hA : A ⊆ U) (hB : B ⊆ U) (hab : Disjoint A B)
    (hj : ∀ z ∈ J, d ≤ z.2) (hq : ∀ z ∈ J, ∀ i ∈ B, 4 * z.2 ≤ ‖p i - z.1‖) :
    cmi (finiteEntropy ν U) A ∅ B ≤
      2 * ((A \ records p U A J).card * Real.log 2) + (J.card : ℝ) * (3 * e) := by
  rw [← Pinned.info_unpinned ν hA hB]
  exact (h.read (Pinned.law ν U) hd hA hB hab hj hq).trans
    (add_le_add_left (remaining_le ν (records_sub hA) hA hB hab) _)

end UniqueCFT.Entropy.Half
end
