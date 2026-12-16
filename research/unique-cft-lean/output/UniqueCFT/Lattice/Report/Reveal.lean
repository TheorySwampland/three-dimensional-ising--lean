module

public import UniqueCFT.Lattice.Report.PinMean
public import UniqueCFT.Lattice.Report.PinJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reveal a family of disjoint blocks one at a time. Given any common
history, the next block uses the single-cell estimate. The residual term
is a comparison after all blocks have been fixed to the same values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern cylinder)
open Collar (givenPins pin pin_local pin_nonneg pin_integral)
open scoped Classical

variable {ι : Type*} {ν : CriticalState} {I : Finset ι} {D S : ι → Finset Site}
  {K : ι → SpinConfiguration → ℝ} {B A : Finset Site}
  {X Y f : SpinConfiguration → ℝ} {ε δ : ℝ}

/-- The likelihood of a family of local outcomes, before normalization. -/
def factors (I : Finset ι) (K : ι → SpinConfiguration → ℝ) (σ : SpinConfiguration) : ℝ :=
  ∏ i ∈ I, K i σ

theorem factors_local (h : ∀ i ∈ I, SpinLocal (S i) (K i)) :
    SpinLocal (I.biUnion S) (factors I K) :=
  fun σ τ e => Finset.prod_congr rfl fun i hi => h i hi σ τ fun j hj =>
    e j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)

theorem factors_nonneg (h : ∀ i ∈ I, ∀ σ, 0 ≤ K i σ) (σ) :
    0 ≤ factors I K σ := Finset.prod_nonneg fun i hi => h i hi σ

theorem factors_insert {j : ι} (hj : j ∉ I) (K : ι → SpinConfiguration → ℝ)
    (X : SpinConfiguration → ℝ) :
    (fun σ => X σ * factors (insert j I) K σ) =
      fun σ => X σ * factors I K σ * K j σ := by
  ext σ
  rw [factors, factors, Finset.prod_insert hj]
  ring

private theorem reveal_step (ν : CriticalState) {k : SpinConfiguration → ℝ}
    (hk : SpinLocal A k) (hn : ∀ σ, 0 ≤ k σ)
    (a : Pattern A)
    (hp : 0 < ∫ σ in cylinder a, X σ * k σ ∂ν.val.toMeasure)
    (hq : 0 < ∫ σ in cylinder a, Y σ * k σ ∂ν.val.toMeasure)
    (h : 0 < (∫ σ, X σ * pin a σ ∂ν.val.toMeasure) →
      0 < (∫ σ, Y σ * pin a σ ∂ν.val.toMeasure) →
      |weightedMean ν (fun σ => X σ * pin a σ) f -
        weightedMean ν (fun σ => Y σ * pin a σ) f| ≤ ε) :
    |givenPins ν a (fun σ => X σ * k σ) f - givenPins ν a (fun σ => Y σ * k σ) f| ≤ ε := by
  rw [givenPins_cancel ν a hk hp, givenPins_cancel ν a hk hq,
    givenPins_eq_weighted, givenPins_eq_weighted]
  apply h
  · exact (pin_mul_positive ν a hk hn hp).trans_eq (pin_integral ν a X).symm
  · exact (pin_mul_positive ν a hk hn hq).trans_eq (pin_integral ν a Y).symm

/-- The sum of the per-cell costs does not depend on the number or
probability of compatible microscopic patterns. -/
theorem reveal_bound
    (hs : ∀ i ∈ I, S i ⊆ D i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j))
    (hB : ∀ i ∈ I, Disjoint B (D i))
    (hl : ∀ i ∈ I, SpinLocal (S i) (K i))
    (hn : ∀ i ∈ I, ∀ σ, 0 ≤ K i σ)
    (hm : ∀ i ∈ I, Forgets ν (S i) (D i) (K i) δ)
    (lx : SpinLocal B X) (ly : SpinLocal B Y) (lf : SpinLocal A f)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ) (hf : ∀ σ, |f σ| ≤ 1)
    (hp : 0 < ∫ σ, X σ * factors I K σ ∂ν.val.toMeasure)
    (hq : 0 < ∫ σ, Y σ * factors I K σ ∂ν.val.toMeasure)
    (he : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ht : CompareOn ν (I.biUnion S) X Y f ε) :
    |weightedMean ν (fun σ => X σ * factors I K σ) f -
      weightedMean ν (fun σ => Y σ * factors I K σ) f| ≤ I.card * δ + ε := by
  induction I using Finset.induction_on generalizing B X Y with
  | empty =>
    rw [show (∅ : Finset ι).biUnion S = ∅ by ext; simp] at ht
    simp only [factors, Finset.prod_empty, mul_one, Finset.card_empty, Nat.cast_zero,
      zero_mul, zero_add] at hp hq ⊢
    exact ht.empty hp hq
  | @insert j I hj ih =>
    have h₀ := Finset.mem_insert_self j I
    have h₁ : ∀ i ∈ I, i ∈ insert j I := fun _ h => Finset.mem_insert_of_mem h
    have hsep : Disjoint (I.biUnion S) (D j) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxi hxj
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxi
      have hij : i ≠ j := by rintro rfl; contradiction
      exact Finset.disjoint_left.mp (hd i (h₁ i hi) j h₀ hij) (hs i (h₁ i hi) hxi) hxj
    have hSj := hs j h₀
    have hread : Disjoint (B ∪ I.biUnion S) (D j) :=
      Finset.disjoint_union_left.mpr ⟨hB j h₀, hsep⟩
    have hks := factors_local (fun i hi => hl i (h₁ i hi))
    have hkn := factors_nonneg (fun i hi => hn i (h₁ i hi))
    have hx' (σ) := mul_nonneg (hx σ) (hkn σ)
    have hy' (σ) := mul_nonneg (hy σ) (hkn σ)
    rw [factors_insert hj] at hp hq
    rw [factors_insert hj, factors_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add,
      Nat.cast_one, show ((I.card : ℝ) + 1) * δ + ε = δ + (I.card * δ + ε) by ring]
    refine weightedMean_reveal ν ((lx.product hks).product (hl j h₀))
      ((ly.product hks).product (hl j h₀)) lf
      (fun σ => mul_nonneg (hx' σ) (hn j h₀ σ)) (fun σ => mul_nonneg (hy' σ) (hn j h₀ σ))
      hf hp hq (by positivity)
      (fun g lg hg => hm j h₀ _ hread _ _ g (lx.product hks) (ly.product hks)
        lg hx' hy' hg hp hq) ?_
    intro a ha hb
    refine reveal_step ν (hl j h₀) (hn j h₀) a ha hb ?_
    intro h₁' h₂'
    rw [Finset.biUnion_insert] at ht
    have ht' := ht.join (Disjoint.mono_left hSj hsep.symm) a
    have hd' (i) (hi : i ∈ I) : Disjoint (B ∪ S j) (D i) :=
      Finset.disjoint_union_left.mpr ⟨hB i (h₁ i hi),
        Disjoint.mono_left hSj (hd j h₀ i (h₁ i hi) (by rintro rfl; contradiction))⟩
    have hc (W : SpinConfiguration → ℝ) :
        (fun σ => W σ * factors I K σ * pin a σ) =
          fun σ => W σ * pin a σ * factors I K σ := funext fun _ => mul_right_comm _ _ _
    rw [hc] at h₁' h₂'
    rw [hc, hc]
    exact ih (fun i hi => hs i (h₁ i hi))
      (fun i hi k hk => hd i (h₁ i hi) k (h₁ k hk)) hd'
      (fun i hi => hl i (h₁ i hi)) (fun i hi => hn i (h₁ i hi))
      (fun i hi => hm i (h₁ i hi)) (lx.product (pin_local a)) (ly.product (pin_local a))
      (fun σ => mul_nonneg (hx σ) (pin_nonneg a σ))
      (fun σ => mul_nonneg (hy σ) (pin_nonneg a σ)) h₁' h₂' ht'

end UniqueCFT.Report
end
