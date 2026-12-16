module

public import UniqueCFT.Lattice.Report.Collar.Microscopic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enlarge an endpoint past its observing shell. The correction is
twice the unobserved conditional variation of the added spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

private lemma centered_sum {ι : Type*} [Fintype ι] (a b w : ι → ℝ) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, a i = b i + w i * t) :
    ∑ i, |a i| ≤ |∑ i, a i| + 2 * ∑ i, |b i| := by
  have h₁ : ∑ i, |a i| ≤ (∑ i, |b i|) + (∑ i, w i) * |t| := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ha]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (hw i)])
  have h₂ : (∑ i, w i) * |t| ≤ |∑ i, a i| + ∑ i, |b i| := by
    have he : (∑ i, w i) * t = (∑ i, a i) - ∑ i, b i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [ha i, add_sub_cancel_left]
    rw [← abs_of_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => hw i),
      ← abs_mul, he]
    exact (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs ..) _)
  linarith only [h₁, h₂]

variable {U : Type*} [Fintype U] (ν : CriticalState) (P : Instrument U)
  {A S B : Finset Site}

private def errorTerm (s : Pattern S) (a : Pattern A) (y : Pattern B) : ℝ :=
  triple ν.val y a s - cond ν.val y a * pair ν.val S A s a

private lemma residual_eq (hd : Disjoint A S) (hp : P.sites ⊆ A ∪ S)
    (s : Pattern S) (a : Pattern A) (y : Pattern B) (u : U) :
    residual ν P (joint hd a s) u y =
      (localRule P _ (joint hd a s)).mass u * errorTerm ν s a y +
      (pair ν.val S A s a * (localRule P _ (joint hd a s)).mass u) *
        (cond ν.val y a - P.jointPattern ν u y / (P.law ν.val).mass u) := by
  have h₁ : pair ν.val (A ∪ S) B (joint hd a s) y = triple ν.val y a s := by
    rw [pair, triple, joint_cylinder]
    exact congrArg ν.val.toMeasure.real (by ac_rfl)
  have h₂ : ν.val.toMeasure.real (cylinder (joint hd a s)) = pair ν.val S A s a := by
    rw [pair, joint_cylinder, Set.inter_comm]
  rw [residual, between_local ν P hp, joint_local ν P hp, h₁, h₂, errorTerm]
  ring

private lemma residual_bound (hd : Disjoint A S) (hp : P.sites ⊆ A ∪ S)
    (a : Pattern A) (y : Pattern B) (u : U) :
    ∑ s, |residual ν P (joint hd a s) u y| ≤ |residual ν P a u y| +
      2 * ∑ s, (localRule P _ (joint hd a s)).mass u * |errorTerm ν s a y| := by
  rw [← residual_sum ν P hd a u y]
  have h := centered_sum (fun s => residual ν P (joint hd a s) u y)
    (fun s => (localRule P _ (joint hd a s)).mass u * errorTerm ν s a y)
    (fun s => pair ν.val S A s a * (localRule P _ (joint hd a s)).mass u)
    (cond ν.val y a - P.jointPattern ν u y / (P.law ν.val).mass u)
    (fun _ => mul_nonneg (Entropy.Transfer.pair_nonneg _ _ _) (Law.positive _ _).le)
    (fun s => residual_eq ν P hd hp s a y u)
  simpa only [abs_mul, abs_of_pos (Law.positive _ _)] using h

private lemma fiber_bound (hd : Disjoint A S) (hp : P.sites ⊆ A ∪ S)
    (a : Pattern A) (y : Pattern B) :
    (∑ u, ∑ s, |residual ν P (joint hd a s) u y|) ≤
      (∑ u, |residual ν P a u y|) + 2 * ∑ s : Pattern S, |errorTerm ν s a y| := by
  refine (Finset.sum_le_sum fun u _ => residual_bound ν P hd hp a y u).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Law.total, one_mul]

/-- No requirement that the report use only the smaller record. -/
theorem spinDefect_union (hd : Disjoint A S) (hp : P.sites ⊆ A ∪ S) (B : Finset Site) :
    P.spinDefect ν (A ∪ S) B ≤ P.spinDefect ν A B + 2 * loss ν.val S A B := by
  rw [Instrument.spinDefect_eq ν P (A ∪ S) B, Instrument.spinDefect_eq ν P A B, loss_comm ν.val S A B,
    loss_eq_sum]
  change (∑ x : Pattern (A ∪ S), ∑ y : Pattern B, ∑ u, |residual ν P x u y|) ≤
    (∑ a : Pattern A, ∑ y : Pattern B, ∑ u, |residual ν P a u y|) +
      2 * ∑ y : Pattern B, ∑ a : Pattern A, ∑ s : Pattern S, |errorTerm ν s a y|
  rw [← Equiv.sum_comp (Entropy.split hd rfl).symm, Fintype.sum_prod_type]
  conv_rhs =>
    rhs
    rhs
    rw [Finset.sum_comm]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_comm]
  exact fiber_bound ν P hd hp a y

theorem spinDefect_enlarge {X : Finset Site} (ha : A ⊆ X) (hp : P.sites ⊆ X)
    (B : Finset Site) :
    P.spinDefect ν X B ≤ P.spinDefect ν A B + 2 * loss ν.val (X \ A) A B := by
  have he : A ∪ (X \ A) = X := by
    ext x
    simp
    exact fun h => ha h
  have hd : Disjoint A (X \ A) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  simpa only [he] using spinDefect_union ν P hd (hp.trans he.symm.subset) B

end UniqueCFT.Report.Collar
end
