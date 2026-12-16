module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitExtra
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-! A finite list of tests shares one decomposition. The tests may
depend on every point of the path. Their edge work is retained with its
sign, so monotone tests give a nonnegative credit in every packet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p J : ℕ → E} {l : ℕ → ℝ} {n : ℕ}

def rateCredit (p : ℕ → E) (l : ℕ → ℝ) (U : ℕ → E) (i : ℕ) : ℝ :=
  if i = 0 then 0 else l (i-1)*⟪p i-p (i-1),U i-U (i-1)⟫

theorem rateCredit_nonneg {U : ℕ → E} (hl : ∀ i, 0 ≤ l i)
    (h : ∀ i < n, 0 ≤ ⟪p (i+1)-p i,U (i+1)-U i⟫) (i : ℕ) (hi : i ≤ n) :
    0 ≤ rateCredit p l U i := by
  cases i with
  | zero => exact le_of_eq (ite_eq_left rfl).symm
  | succ i =>
    rw [rateCredit,ite_eq_right (Nat.succ_ne_zero i),Nat.succ_sub_one]
    exact mul_nonneg (hl i) (h i hi)

theorem rateCredit_self (p : ℕ → E) (l : ℕ → ℝ) (i : ℕ) :
    rateCredit p l p i = credit p l i := by
  rw [rateCredit,credit,real_inner_self_eq_norm_sq]

theorem test_sum (h : ∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k))
    (U : ℕ → E) (k : ℕ) :
    (∑ i ∈ range (k+1), (⟪J i,U i⟫ + rateCredit p l U i)) =
      ⟪∑ i ∈ range (k+1), J i,U k⟫ := by
  induction k with
  | zero =>
    rw [sum_range_one,rateCredit,ite_eq_left rfl,add_zero,sum_range_one]
  | succ k ih =>
    rw [sum_range_succ,ih,sum_range_succ J (k+1),rateCredit,ite_eq_right (Nat.succ_ne_zero k),
      Nat.succ_sub_one,h,inner_add_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_left]
    ring

variable [Fintype ι]

private def readings (p J : ℕ → E) (l : ℕ → ℝ) (U : ι → ℕ → E) (i : ℕ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun r => ⟪J i,U r i⟫ + rateCredit p l (U r) i)

omit [Fintype ι] in
private theorem tests_zero (h : ∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k))
    (U : ι → ℕ → E) (k : ℕ) (he : (∑ i ∈ range (k+1), J i) = 0) :
    (∑ i ∈ range (k+1), readings p J l U i) = 0 := by
  apply PiLp.ext
  intro r
  change EuclideanSpace.projₗ r (∑ i ∈ range (k+1), readings p J l U i) = 0
  rw [map_sum]
  exact (test_sum h (U r) k).trans (by rw [he,inner_zero_left])

private theorem net_readings {w : Fin (n+1) → ℝ} {U : ι → ℕ → E}
    (he : net (fun i : Fin (n+1) => readings p J l U i) w = 0) (r : ι) :
    (∑ i, w i * ⟪J i,U r i⟫) = -(∑ i, w i * rateCredit p l (U r) i) := by
  have hm := congrArg (EuclideanSpace.projₗ r : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) he
  rw [← net_map,net,map_zero] at hm
  change (∑ i, w i * (⟪J i,U r i⟫ + rateCredit p l (U r) i)) = 0 at hm
  simp only [mul_add,sum_add_distrib] at hm
  exact eq_neg_of_add_eq_zero_left hm

theorem calibrated_uniform (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (p J : ℕ → E) (l : ℕ → ℝ) (n : ℕ) (U : ι → ℕ → E),
      (∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) → l n = 0 →
      let v := fun i : Fin (n+1) => J i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧
        (∀ k < n, (∑ j, ‖flow Fin.val v (u j) k‖) ≤ C*‖flow Fin.val v 1 k‖) ∧
        (∀ j r, (∑ i, u j i * ⟪v i,U r i⟫) = -(∑ i, u j i * rateCredit p l (U r) i)) := by
  obtain ⟨N,C,hC,hcomp⟩ := extra_uniform E (EuclideanSpace ℝ ι)
  refine ⟨N,C,hC,?_⟩
  intro p J l n U h hl v
  obtain ⟨m,u,hu,he,hsize,hnet,hcost,ht⟩ := hcomp J (readings p J l U)
    n (by rw [h,hl,zero_smul])
    (fun k _ => tests_zero h U k)
  refine ⟨m,u,hu,he,hsize,hnet,hcost,?_⟩
  exact fun j => net_readings (U := U) (p := p) (J := J) (l := l) (ht j)

theorem calibration (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (p J : ℕ → E) (l : ℕ → ℝ) (n : ℕ) (U : ι → ℕ → E),
      (∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) → l n = 0 →
      let v := fun i : Fin (n+1) => J i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val v (u j)) ≤ C*fare p J n ∧
        (∀ j r, (∑ i, u j i * ⟪v i,U r i⟫) = -(∑ i, u j i * rateCredit p l (U r) i)) := by
  obtain ⟨N,C,hC,hcomp⟩ := calibrated_uniform E ι
  refine ⟨N,C,hC,?_⟩
  intro p J l n U h hl v
  obtain ⟨m,u,hu,he,hsize,hnet,hcost,ht⟩ := hcomp p J l n U h hl
  have hb := uniform_cost hcost (fun i => norm_nonneg (p (i+1)-p i))
  exact ⟨m,u,hu,he,hsize,hnet,hb.trans_eq (congrArg (C*·) (cost_path p J n)),ht⟩

theorem calibrated_current (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
      (n : ℕ) (U : ι → ℕ → E), l n = 0 → (∀ i, 0 ≤ l i) →
      let J := fun i : Fin (n+1) => current F p l b a i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net J (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
          C * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
        (∀ j r, (∑ i, u j i * ⟪J i,U r i⟫) = -(∑ i, u j i * rateCredit p l (U r) i)) := by
  obtain ⟨N,C,hC,h⟩ := calibration E ι
  refine ⟨N,C,hC,?_⟩
  intro F p l b a n U hl hℓ J
  obtain ⟨m,u,hu,hs,hsize,hnet,hb,hm⟩ :=
    h p (current F p l b a) l n U (current_sum F p l b a) hl
  rw [fare_current F p b a hℓ] at hb
  exact ⟨m,u,hu,hs,hsize,hnet,hb,hm⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
