module

public import UniqueCFT.Entropy.SweepRoot
import Mathlib.Tactic.Linarith

/-! Infinite conditioning at a single lattice site. The symmetric root
uses two finite-volume limits, one on each side. This keeps the complement
law independent of any duality assumption for infinite algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {A B : Set Site}

/-- Remove the root before reading each finite condition. -/
def observed (A : Set Site) (W : Finset Site) : Finset Site := by
  classical
  exact (W.erase 0).filter fun i => i ∈ A

@[simp] theorem mem_observed (A : Set Site) (W : Finset Site) (i : Site) :
    i ∈ observed A W ↔ (i ≠ 0 ∧ i ∈ W) ∧ i ∈ A := by
  classical
  simp only [observed, Finset.mem_filter, Finset.mem_erase]

theorem observed_mono {U V : Finset Site} (h : A ⊆ B) (hw : U ⊆ V) :
    observed A U ⊆ observed B V := by
  intro i hi
  obtain ⟨⟨h₀, hU⟩, hA⟩ := (mem_observed _ _ _).mp hi
  exact (mem_observed _ _ _).mpr ⟨⟨h₀, hw hU⟩, h hA⟩

theorem observed_ne (A : Set Site) (W : Finset Site) : 0 ∉ observed A W := by simp

def lower (S : Finset Site → ℝ) (A : Set Site) : ℝ :=
  ⨅ W : Finset Site, increment S 0 (observed A W)

/-- Symmetrized increment at infinite conditioning. -/
def score (S : Finset Site → ℝ) (A : Set Site) : ℝ :=
  (lower S A - lower S Aᶜ) / 2

private theorem bounded (hb : SiteBound S M) (A : Set Site) :
    BddBelow (range fun W => increment S 0 (observed A W)) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact (abs_le.mp (hb 0 (observed A W))).1

theorem lower_bound (hb : SiteBound S M) (A : Set Site) : |lower S A| ≤ M := by
  refine abs_le.mpr ⟨le_ciInf fun W => (abs_le.mp (hb 0 (observed A W))).1, ?_⟩
  exact (ciInf_le (bounded hb A) ∅).trans (abs_le.mp (hb 0 (observed A ∅))).2

theorem lower_antitone (hs : Submodular S) (hb : SiteBound S M) (h : A ⊆ B) :
    lower S B ≤ lower S A := by
  apply le_ciInf
  intro W
  exact (ciInf_le (bounded hb B) W).trans
    (hs.increment_antitone (observed_mono h (Finset.Subset.refl W)) (observed_ne _ _))

theorem tendsto_lower (hs : Submodular S) (hb : SiteBound S M) (A : Set Site) :
    Tendsto (fun W => increment S 0 (observed A W)) atTop (𝓝 (lower S A)) := by
  refine tendsto_atTop_ciInf ?_ (bounded hb A)
  intro U V h
  exact hs.increment_antitone (observed_mono (Subset.rfl) h) (observed_ne _ _)

theorem score_bound (hb : SiteBound S M) (A : Set Site) : |score S A| ≤ M := by
  unfold score
  obtain ⟨h₁,h₂⟩ := abs_le.mp (lower_bound hb A)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (lower_bound hb Aᶜ)
  exact abs_le.mpr ⟨by linarith only [h₁,h₄], by linarith only [h₂,h₃]⟩

theorem score_antitone (hs : Submodular S) (hb : SiteBound S M) (h : A ⊆ B) :
    score S B ≤ score S A :=
  div_le_div_of_nonneg_right (sub_le_sub (lower_antitone hs hb h)
    (lower_antitone hs hb (compl_subset_compl.mpr h))) (by norm_num)

@[simp] theorem score_compl (S : Finset Site → ℝ) (A : Set Site) :
    score S Aᶜ = -score S A := by
  rw [score, score, compl_compl, ← neg_div, neg_sub]

theorem tendsto_score (hs : Submodular S) (hb : SiteBound S M) (A : Set Site) :
    Tendsto (fun W => (increment S 0 (observed A W) - increment S 0 (observed Aᶜ W)) / 2)
      atTop (𝓝 (score S A)) :=
  ((tendsto_lower hs hb A).sub (tendsto_lower hs hb Aᶜ)).div_const _

variable {X : Type*} [MeasurableSpace X] {K : X → Set Site}

theorem measurable_lower (S : Finset Site → ℝ) (h : ∀ i, MeasurableSet {x | i ∈ K x}) :
    Measurable (fun x => lower S (K x)) := by
  apply Measurable.iInf
  intro W
  apply (measurable_of_countable (increment S 0)).comp
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_observed]
  apply measurableSet_setOfPred.mp
  exact MeasurableSet.inter (measurableSet_setOfPred.mpr
    (measurable_const (a := (i ≠ 0 ∧ i ∈ W)))) (h i)

theorem measurable_score (S : Finset Site → ℝ) (h : ∀ i, MeasurableSet {x | i ∈ K x}) :
    Measurable (fun x => score S (K x)) :=
  ((measurable_lower S h).sub (measurable_lower S
    (K := fun x => (K x)ᶜ) (fun i => (h i).compl))).div_const _

end UniqueCFT.Entropy.Sweep.TwoSided
end
