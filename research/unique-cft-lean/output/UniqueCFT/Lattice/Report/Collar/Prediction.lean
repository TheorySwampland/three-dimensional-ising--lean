module

public import UniqueCFT.Lattice.Mixing.GermGap
public import UniqueCFT.Lattice.Report.Bridge
import Mathlib.Tactic.Ring

/-! The conditional variation of two spin records on a common record.
The primal formula uses cylinder probabilities. Its equivalent prediction
formula permits all three sets to overlap and handles null cylinders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : ProbabilityMeasure SpinConfiguration) {X A B C : Finset Site}

/-- Conditional probability of a pattern given a finite record. -/
def cond (x : Pattern X) (a : Pattern A) : ℝ :=
  pair ν X A x a / ν.toMeasure.real (cylinder a)

/-- Evaluate the finite conditional table on the observed spins. -/
def pred (x : Pattern X) (A : Finset Site) (σ : SpinConfiguration) : ℝ :=
  cond ν x (readPattern A σ)

lemma pred_local (x : Pattern X) (A : Finset Site) :
    SpinLocal A (pred ν x A) := by
  intro σ τ h
  exact congrArg (cond ν x) (funext fun i => h i.val i.property)

lemma pred_nonneg (x : Pattern X) (A : Finset Site) (σ : SpinConfiguration) :
    0 ≤ pred ν x A σ :=
  div_nonneg (Entropy.Transfer.pair_nonneg _ _ _) measureReal_nonneg

lemma sum_cond (X : Finset Site) (a : Pattern A) (ha : 0 < ν.toMeasure.real (cylinder a)) :
    ∑ x : Pattern X, cond ν x a = 1 := by
  rw [show (∑ x : Pattern X, cond ν x a) = (∑ x, pair ν X A x a) /
    ν.toMeasure.real (cylinder a) by simp only [cond, Finset.sum_div]]
  exact (congrArg (· / ν.toMeasure.real (cylinder a))
    (Entropy.Transfer.col_pair ν X a)).trans (div_self ha.ne')

private def seen (x : Pattern X) (σ : SpinConfiguration) : ℝ :=
  if readPattern X σ = x then 1 else 0

private lemma seen_local (x : Pattern X) : SpinLocal X (seen x) := by
  intro σ τ h
  have he : readPattern X σ = readPattern X τ := funext fun i => h i.val i.property
  simp only [seen, he]

private lemma pred_eq (x : Pattern X) (A : Finset Site) :
    pred ν x A = recordPrediction ν X A (seen x) := by
  funext σ
  have he (a : Pattern X) : readPattern X (extendSpin X a) = a := by
    funext i
    simp [readPattern, extendSpin, i.property]
  simp [pred, cond, recordPrediction, recordMean, seen, he]

lemma pred_pair (x : Pattern X) (h : A ⊆ B) {F : SpinConfiguration → ℝ}
    (hf : SpinLocal A F) :
    (∫ σ, pred ν x B σ * F σ ∂ν.toMeasure) =
      ∫ σ, pred ν x A σ * F σ ∂ν.toMeasure := by
  rw [pred_eq, pred_eq]
  exact (recordPrediction_pair ν (seen_local x) (hf.mono h)).trans
    (recordPrediction_pair ν (seen_local x) hf).symm

/-- Unhalved mean variation between two forecasts of the same pattern. -/
def variationOf (X A B : Finset Site) : ℝ :=
  ∑ x : Pattern X, ∫ σ, |pred ν x B σ - pred ν x A σ| ∂ν.toMeasure

/-- Mean absolute discrepancy from conditional independence. -/
def loss (X A B : Finset Site) : ℝ := variationOf ν X A (A ∪ B)

lemma loss_nonneg (X A B : Finset Site) : 0 ≤ loss ν X A B :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

lemma cylinder_union (A B : Finset Site) (σ : SpinConfiguration) :
    cylinder (readPattern (A ∪ B) σ) =
      cylinder (readPattern B σ) ∩ cylinder (readPattern A σ) := by
  ext τ
  change readPattern (A ∪ B) τ = readPattern (A ∪ B) σ ↔
    readPattern B τ = readPattern B σ ∧ readPattern A τ = readPattern A σ
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h ⟨i.val, Finset.mem_union_right _ i.property⟩,
      funext fun i => congrFun h ⟨i.val, Finset.mem_union_left _ i.property⟩⟩
  · rintro ⟨hb, ha⟩
    funext i
    rcases Finset.mem_union.mp i.property with hi | hi
    · exact congrFun ha ⟨i.val, hi⟩
    · exact congrFun hb ⟨i.val, hi⟩

lemma pred_union (x : Pattern X) (A B : Finset Site) (σ : SpinConfiguration) :
    pred ν x (A ∪ B) σ =
      triple ν x (readPattern A σ) (readPattern B σ) /
        pair ν B A (readPattern B σ) (readPattern A σ) := by
  simp only [pred, cond, pair, triple, cylinder_union, Set.inter_assoc]

/-- Raw finite-table version. No strict positivity hypothesis is needed. -/
lemma loss_eq_sum (X A B : Finset Site) :
    loss ν X A B =
      ∑ x : Pattern X, ∑ a : Pattern A, ∑ b : Pattern B,
        |triple ν x a b - cond ν x a * pair ν B A b a| := by
  unfold loss variationOf
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [pred_union]
  rw [show (∫ σ, |triple ν x (readPattern A σ) (readPattern B σ) /
      pair ν B A (readPattern B σ) (readPattern A σ) - pred ν x A σ| ∂ν.toMeasure) =
      ∑ a, ∑ b, pair ν B A b a * |triple ν x a b / pair ν B A b a - cond ν x a| from
      pattern_pair_integral ν B A (fun a b => |triple ν x a b / pair ν B A b a - cond ν x a|)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have ht : triple ν x a b / pair ν B A b a * pair ν B A b a = triple ν x a b := by
    by_cases hz : pair ν B A b a = 0
    · have he : triple ν x a b = 0 :=
        le_antisymm ((measureReal_mono
          (show (cylinder x ∩ cylinder b) ∩ cylinder a ⊆ cylinder b ∩ cylinder a from
            fun _ h => ⟨h.1.2, h.2⟩)).trans hz.le) measureReal_nonneg
      rw [he, zero_div, zero_mul]
    exact div_mul_cancel₀ _ hz
  have hv (u : ℝ) : pair ν B A b a * |u| = |u * pair ν B A b a| := by
    rw [abs_mul, abs_of_nonneg (Entropy.Transfer.pair_nonneg ν b a), mul_comm]
  rw [hv, sub_mul, ht]

lemma loss_comm (X A B : Finset Site) : loss ν X A B = loss ν B A X := by
  rw [loss_eq_sum, loss_eq_sum, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun b : Pattern B => fun a : Pattern A =>
      ∑ x : Pattern X, |triple ν b a x - cond ν b a * pair ν X A x a|)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
  have he : triple ν x a b = triple ν b a x := by
    unfold triple
    rw [Set.inter_comm (cylinder x)]
  rw [he, cond, cond, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_comm (pair ν X A x a)]

end UniqueCFT.Report.Collar
end
