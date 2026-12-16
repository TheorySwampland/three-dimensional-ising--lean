module

public import UniqueCFT.Lattice.Report.HistoryPosterior
public import UniqueCFT.Lattice.Report.Ambient
import Mathlib.Tactic.Linarith

/-! Single-cell insensitivity to exterior evidence. Histories may contain
arbitrary other letters and hard pins. Their normalizations only have to
be positive. No lower bound on a history probability is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D Mixing
open Entropy (Pattern readPattern)
open Entropy.Transfer (pair Separates)
open scoped Classical

/-- Conditional reading under a nonnegative weight. -/
def weightedMean (ν : CriticalState) (w f : SpinConfiguration → ℝ) : ℝ :=
  (∫ σ, w σ * f σ ∂ν.val.toMeasure) / (∫ σ, w σ ∂ν.val.toMeasure)

/-- After weighting by the target letter K, changing any exterior
history outside D costs at most ε on every bounded reading in s. -/
def Forgets (ν : CriticalState) (s D : Finset Site) (K : SpinConfiguration → ℝ) (ε : ℝ) : Prop :=
  ∀ (B : Finset Site), Disjoint B D → ∀ L M f : SpinConfiguration → ℝ,
    SpinLocal B L → SpinLocal B M → SpinLocal s f →
    (∀ σ, 0 ≤ L σ) → (∀ σ, 0 ≤ M σ) → (∀ σ, |f σ| ≤ 1) →
    0 < (∫ σ, L σ * K σ ∂ν.val.toMeasure) →
    0 < (∫ σ, M σ * K σ ∂ν.val.toMeasure) →
    |weightedMean ν (fun σ => L σ * K σ) f -
      weightedMean ν (fun σ => M σ * K σ) f| ≤ ε

variable {s D B H : Finset Site} {A : Type*} [Fintype A] {C ε : ℝ}
  (ν : CriticalState) (T : Pattern s → Law A) (a : A)

theorem weightedMean_deviation {L f : SpinConfiguration → ℝ}
    (hs : Separates ν.val s H B) (hc : 0 < C) (ho : CrossRatioBound (pair ν.val H B) C)
    (hl : SpinLocal B L) (hf : SpinLocal s f) (hn : ∀ σ, 0 ≤ L σ) (hb : ∀ σ, |f σ| ≤ 1)
    (hpos : 0 < ∫ σ, L σ * (T (readPattern s σ)).mass a ∂ν.val.toMeasure) :
    |weightedMean ν (fun σ => L σ * (T (readPattern s σ)).mass a) f -
      ((microscopic ν s).posterior T a).mean (Transfer.record f)| ≤
        C * loss (microscopic ν s) (microscopic ν H) T (kernel ν s H) a := by
  have hl' : Transfer.Reads B L := hl
  have hf' : Transfer.Reads s f := hf
  have he : ∃ σ, 0 < L σ := by
    by_contra! hh
    have hz (σ) := le_antisymm (hh σ) (hn σ)
    simp only [hz, zero_mul, integral_zero, lt_self_iff_false] at hpos
  obtain ⟨σ, hσ⟩ := he
  let W : History B := ⟨Transfer.record L, fun _ => hn _,
    readPattern B σ, by rwa [hl'.record_eq]⟩
  have hw (τ) : W.weight (readPattern B τ) = L τ := hl'.record_eq τ
  have h := ((microscopic ν s).posterior T a).mean_difference
    (W.posterior ν T a (W.positive_of_cut ν hs hc ho)) (f := Transfer.record f) (fun _ => hb _)
  have hi := h.trans (W.posterior_distance ν T a hs hc ho)
  rw [History.posterior_mean] at hi
  simpa only [weightedMean, History.evidence, hw, hf'.record_eq, mul_one, mul_assoc] using hi

theorem forgets_of_loss (hc : 0 < C)
    (hsep : ∀ B, Disjoint B D →
      Separates ν.val s H B ∧ CrossRatioBound (pair ν.val H B) C)
    (he : 2 * C * loss (microscopic ν s) (microscopic ν H) T (kernel ν s H) a ≤ ε) :
    Forgets ν s D (fun σ => (T (readPattern s σ)).mass a) ε := by
  intro B hB L M f hl hm hf hn hn' hb hp hp'
  obtain ⟨hs, ho⟩ := hsep B hB
  have h₁ := weightedMean_deviation ν T a hs hc ho hl hf hn hb hp
  have h₂ := weightedMean_deviation ν T a hs hc ho hm hf hn' hb hp'
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by linarith only [he]))

end UniqueCFT.Report
end
