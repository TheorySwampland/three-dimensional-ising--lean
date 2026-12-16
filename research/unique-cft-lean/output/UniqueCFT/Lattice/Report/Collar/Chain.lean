module

public import UniqueCFT.Lattice.Report.Collar.Energy
public import UniqueCFT.Lattice.Report.Collar.Translation
import Mathlib.Tactic.Linarith

/-! Successive copies of the same test can be charged to one relative
second moment. The far set may include different additional pins for
each copy. No disjointness or probability lower bound is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Grid

variable {ν : CriticalState} {X S A U : Finset Site} {K : ℝ}

lemma dominates_of_odds (A : Finset Site) (hK : 1 ≤ K) (he : BoxOdds S X (K - 1)) :
    Dominates ν.val X A (A ∪ S) K := by
  intro x
  filter_upwards [ae_record_pos ν.val A, ae_record_pos ν.val (A ∪ S)] with σ h₁ h₂
  rw [cylinder_union] at h₂
  let a := readPattern A σ
  let s := readPattern S σ
  change 0 < Entropy.Transfer.pair ν.val S A s a at h₂
  have h := (le_abs_self _).trans
    (critical_record_gap ν (sub_nonneg.mpr hK) he s a x)
  rw [pred_union]
  change triple ν.val x a s / pair ν.val S A s a ≤
    K * (pair ν.val X A x a / ν.val.toMeasure.real (cylinder a))
  rw [← mul_div_assoc, div_le_div_iff₀ h₂ h₁]
  have ht : triple ν.val x a s = triple ν.val s a x := by
    unfold triple
    rw [Set.inter_comm (cylinder x)]
  rw [ht]
  dsimp [a, s] at *
  linarith only [h]

lemma dominates_of_increment {C : Finset Site} (hC : C ⊆ A) (hK : 1 ≤ K)
    (he : BoxOdds (A \ C) X (K - 1)) :
    Dominates ν.val X C A K := by
  have hu : C ∪ (A \ C) = A := by
    ext i
    simp
    exact fun hi => hC hi
  simpa only [hu] using (dominates_of_odds (ν := ν) C hK he)

/-- The charge argument also applies when a common separating set
permits extra pins to be inserted at no cost. -/
theorem chain_bound (ν : ProbabilityMeasure SpinConfiguration) (U : Finset Site)
    (C : ℕ → Finset Site) (N : ℕ) (ℓ : ℝ)
    (hdom : ∀ i ≤ N, Dominates ν U (C 0) (C i) K)
    (hstep : ∀ i < N, C i ⊆ C (i + 1))
    (hsmall : 0 ≤ ℓ) (hcost : ∀ i < N, ℓ ≤ 2 * variationOf ν U (C i) (C (i + 1))) :
    N * ℓ ^ 2 ≤ 4 * (K - 1) := by
  have h (i : ℕ) (hi : i ≤ N) :
      C 0 ⊆ C i ∧ (i : ℝ) * ℓ ^ 2 ≤ 4 * (energy ν U (C 0) (C i) - 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨hs, hp⟩ := ih (by omega)
      have ht := hstep i hi
      have he := charge ν hs ht (hdom i (by omega)) (hdom (i+1) hi)
      have hh := pow_le_pow_left₀ hsmall (hcost i hi) 2
      refine ⟨hs.trans ht, ?_⟩
      push_cast
      linarith only [hp, he, hh]
  obtain ⟨hs, hn⟩ := h N le_rfl
  exact hn.trans (by linarith only [energy_upper ν hs (hdom N le_rfl)])

/-- Uniform critical-state comparison on an arbitrary nested record.
Only the sites acquired after the initial record must be far from U. -/
theorem exists_chain (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (K : ℝ), 1 ≤ b ∧ 1 ≤ K ∧ ∀ (o : Site) (R : ℕ), b ≤ R →
      ∀ (N : ℕ) (C : ℕ → Finset Site) (U : Finset Site),
      (∀ i < N, C i ⊆ C (i + 1)) →
      (∀ i ≤ N, ∀ x ∈ C i \ C 0, latticeRadius (x - o) ≤ k * R) →
      (∀ i ≤ N, ∀ x ∈ C i \ C 0, ∀ y ∈ U, R ≤ latticeRadius (y - x)) →
      ∀ ℓ : ℝ, 0 ≤ ℓ → (∀ i < N, ℓ ≤ 2 * variationOf ν.val U (C i) (C (i + 1))) →
        N * ℓ ^ 2 ≤ 4 * (K - 1) := by
  obtain ⟨b, K, hb, hK, ho⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b, K, hb, hK, ?_⟩
  intro o R hr N C U hstep hnear hfar ℓ hl hc
  refine chain_bound ν.val U C N ℓ ?_ hstep hl hc
  intro i hi
  have hsub : C 0 ⊆ C i := by
    induction i with
    | zero => exact Finset.Subset.refl _
    | succ i ih => exact (ih (by omega)).trans (hstep i hi)
  apply dominates_of_increment hsub hK
  refine Filter.Eventually.of_forall fun n => ?_
  rw [show 1 + (K - 1) = K by ring]
  exact ho (box n) o R hr _ _ (fun _ hx => hnear i hi _ (mem_boxFragment.mp hx))
    (fun _ hx _ hy => hfar i hi _ (mem_boxFragment.mp hx) _ (mem_boxFragment.mp hy))

/-- Local cost of one translated copy. -/
theorem translated_step (ν : CriticalState) (d : Site) {C C' B : Finset Site}
    (hC : C ⊆ translate d A) (hA : translate d A ⊆ C ∪ U)
    (hB : translate d B ⊆ U) (he : C' = C ∪ translate d S) :
    loss ν.val S A B ≤ 2 * variationOf ν.val U C C' := by
  rw [← loss_translate ν d, he]
  exact loss_le_twice ν.val _ hC hA hB

end UniqueCFT.Report.Collar
end
