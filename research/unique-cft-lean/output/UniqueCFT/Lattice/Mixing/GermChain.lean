module

public import UniqueCFT.Lattice.Mixing.GermGap
import Mathlib.Tactic.Linarith

/-!
# Squared prediction errors for a chain of records

Each patch is compared in every background, so the same estimate applies
after the preceding patches and the initial record have been observed.
The squared errors add by orthogonality, with no disjointness assumption.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {T B : Finset Site} (A : Finset Site)
  {F : SpinConfiguration → ℝ}

theorem recordEnergy_increment_le {ε : ℝ} (he : 0 ≤ ε) (h : BoxOdds B T ε)
    (lf : SpinLocal T F) (hf : ∀ σ, |F σ| ≤ 1) :
    recordEnergy ν.val T (A ∪ B) F - recordEnergy ν.val T A F ≤ ε ^ 2 := by
  rw [← recordPrediction_increment ν.val lf Finset.subset_union_left]
  have hl := (recordPrediction_local ν.val T (A ∪ B) F).sub
    ((recordPrediction_local ν.val T A F).mono Finset.subset_union_left)
  have hpoint := recordPrediction_gap ν A he h F hf
  have hb := integral_mono_ae (hl.square.integrable ν.val) (integrable_const (ε ^ 2))
    (hpoint.mono fun σ hσ => (sq_le_sq.mpr (hσ.trans (le_abs_self _))))
  simpa using hb

variable {ι : Type*} (I : Finset ι) (P : ι → Finset Site) (ε : ι → ℝ)

theorem recordEnergy_chain (he : ∀ i ∈ I, 0 ≤ ε i)
    (h : ∀ i ∈ I, BoxOdds (P i) T (ε i))
    (lf : SpinLocal T F) (hf : ∀ σ, |F σ| ≤ 1) :
    recordEnergy ν.val T (A ∪ I.biUnion P) F - recordEnergy ν.val T A F ≤
      ∑ i ∈ I, (ε i) ^ 2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have h₁ := ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
      (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have h₂ := recordEnergy_increment_le ν (A ∪ I.biUnion P)
      (he i (Finset.mem_insert_self _ _)) (h i (Finset.mem_insert_self _ _)) lf hf
    rw [Finset.biUnion_insert, Finset.union_comm (P i), ← Finset.union_assoc,
      Finset.sum_insert hi]
    linarith only [h₁, h₂]

/-- An arbitrary initial record and an overlapping cover of the new sites. -/
theorem recordPrediction_error_of_cover (hp : ∀ i ∈ I, P i ⊆ B)
    (hcov : ∀ x ∈ B, ∃ i ∈ I, x ∈ P i) (he : ∀ i ∈ I, 0 ≤ ε i)
    (h : ∀ i ∈ I, BoxOdds (P i) T (ε i))
    (lf : SpinLocal T F) (hf : ∀ σ, |F σ| ≤ 1) :
    (∫ σ, (recordPrediction ν.val T (A ∪ B) F σ -
      recordPrediction ν.val T A F σ) ^ 2 ∂ν.val.toMeasure) ≤ ∑ i ∈ I, (ε i) ^ 2 := by
  have hb : I.biUnion P = B := by
    ext x
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨i, hi, hx⟩ => hp i hi hx, hcov x⟩
  rw [recordPrediction_increment ν.val lf Finset.subset_union_left, ← hb]
  exact recordEnergy_chain ν A I P ε he h lf hf

end UniqueCFT.Mixing

end
