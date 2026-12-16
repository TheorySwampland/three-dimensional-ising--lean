module

public import UniqueCFT.Lattice.Report.Collar.PinnedCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparing arbitrary exterior weights through the uncovered part of
a cut. Each patch may overlap all earlier patches. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A B P S T : Finset Site}
    {X Y G F H : SpinConfiguration → ℝ} {ε : ℝ}

variable {ι : Type*} {I : Finset ι} {L : ι → Finset Site} {e : ι → ℝ}
    {p : SpinConfiguration → ℝ} {η : ℝ}

open Entropy.Transfer (Separates)
open UniqueCFT.Transfer (Boundary)

theorem compare_cut (a : Pattern A) (h : Separates ν.val S (A ∪ I.biUnion L) T)
    (lp : SpinLocal S p) (lf : SpinLocal S F) (lx : SpinLocal T X) (ly : SpinLocal T Y)
    (hp : ∀ σ, 0 ≤ p σ) (hf : ∀ σ, |F σ| ≤ 1)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ)
    (hx' : 0 < ∫ σ in cylinder a, p σ * X σ ∂ν.val.toMeasure)
    (hy' : 0 < ∫ σ in cylinder a, p σ * Y σ ∂ν.val.toMeasure)
    (he : ∀ i ∈ I, 0 ≤ e i) (ho : ∀ i ∈ I, BoxOdds (L i) (S ∪ T) (e i))
    (hη : 0 < η) (hcost : ∑ i ∈ I, (2 * e i)^2 ≤ η^2) :
    |givenPins ν a (fun σ => p σ * X σ) F - givenPins ν a (fun σ => p σ * Y σ) F| ≤
      2 * η := by
  rw [cut_ratio ν h Finset.subset_union_left a lp lf lx hp hf,
    cut_ratio ν h Finset.subset_union_left a lp lf ly hp hf]
  refine compare_pins ν a (lp.product lx) (lp.product ly)
    (fun σ => mul_nonneg (hp σ) (hx σ)) (fun σ => mul_nonneg (hp σ) (hy σ))
    hx' hy' he ho hη hcost (contrast_local _ _ _ _ _) (contrast_bound _ _ _ ?_)
  intro σ
  rw [abs_mul, abs_of_nonneg (hp σ)]
  exact mul_le_of_le_one_right (hp σ) (hf σ)

lemma cover_boundary {U : Set Site} (hb : Boundary U B)
    (hc : ∀ x ∈ B \ A, ∃ i ∈ I, x ∈ L i) :
    Boundary U (A ∪ I.biUnion L) := by
  have hs : B ⊆ A ∪ I.biUnion L := by
    intro i hi
    by_cases hp : i ∈ A
    · exact Finset.mem_union_left _ hp
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr (hc i (Finset.mem_sdiff.mpr ⟨hi,hp⟩)))
  intro n i hi j hj
  exact (hb n i hi j hj).imp (fun h => hs h) (fun h => h.imp_left (fun h' => hs h'))

variable {a s D M : ℝ} {m : ℕ}

lemma patch_odds (u : Narrow.Power) (ha : 0 < a) (hs : a ≤ s) (hd : 0 < D)
    (hsmall : 3 * (u.b : ℝ) * s ≤ D)
    (ht : ∀ i ∈ B, ∀ j ∈ B, a * (latticeRadius (j - i) : ℝ) ≤ 3*s)
    (hfar : ∀ i ∈ B, ∀ j ∈ T, D ≤ a * (latticeRadius (j - i) : ℝ)) :
    BoxOdds B T (u.C * (3 * s / D) ^ u.α) :=
  Filter.Eventually.of_forall fun _ f => u.physical ha hs hd hsmall
    (fun _ hi _ hj => ht _ (mem_boxFragment.mp hi) _ (mem_boxFragment.mp hj))
    (fun _ hi _ hj => hfar _ (mem_boxFragment.mp hi) _ (mem_boxFragment.mp hj)) f

lemma patch_cost (u : Narrow.Power) (hs : 0 < s) (hd : 0 < D)
    (hsmall : 3 * (u.b : ℝ) * s ≤ D) (hm : (m : ℝ)*s ≤ M+s) :
    (∑ _i ∈ Finset.range m, (2 * (u.C * (3 * s / D) ^ u.α))^2) ≤
      (u.cost M D * s ^ (u.α - 1/2))^2 := by
  have hp := u.hC
  have hh := pow_le_pow_left₀ (by positivity) (u.cost_bound hs hd hsmall hm) 2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_trans ?_ hh
  rw [mul_pow (2 * Real.sqrt m) _ 2, mul_pow (2 : ℝ) (Real.sqrt m),
    Real.sq_sqrt (Nat.cast_nonneg m)]
  exact le_of_eq (by ring)

end UniqueCFT.Report.Collar
end
