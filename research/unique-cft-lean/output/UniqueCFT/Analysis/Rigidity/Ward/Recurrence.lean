module

public import UniqueCFT.Analysis.Rigidity.Ward.Window
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Module

/-! Generalized eigenvectors of the shift from discrete scaling.
No diagonalization or choice of Jordan basis is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {T : V →L[ℝ] V}
    {q : ℝ} {m : ℕ} {u : ℕ → V}

theorem difference_map (L : V →L[ℝ] W) (q : ℝ) (u : ℕ → V) :
    difference q (L ∘ u) = L ∘ difference q u := by
  ext n
  simp only [difference_apply,Function.comp_apply,map_sub,map_smul]

theorem Order.map (h : Order q m u) (L : V →L[ℝ] W) : Order q m (L ∘ u) := by
  induction m generalizing u with
  | zero =>
    rw [Order.zero,Order.zero.mp h]
    exact funext fun n => map_zero L
  | succ m ih =>
    rw [Order.succ,difference_map]
    exact ih (Order.succ.mp h)

theorem difference_weight (q r : ℝ) (u : ℕ → V) :
    difference (r*q) (fun n => r^n • u n) = r • (fun n => r^n • difference q u n) := by
  ext n
  rw [difference_apply,Pi.smul_apply,difference_apply,pow_succ]
  module

theorem Order.weight (h : Order q m u) (r : ℝ) :
    Order (r*q) m (fun n => r^n • u n) := by
  induction m generalizing u with
  | zero =>
    rw [Order.zero,Order.zero.mp h]
    exact funext fun n => smul_zero _
  | succ m ih =>
    rw [Order.succ,difference_weight]
    exact (ih (Order.succ.mp h)).smul _

theorem Order.recurrence (hT : (T - q • (1 : V →L[ℝ] V))^m = 0) (h : ∀ n, u (n+1) = T (u n)) :
    Order q m u := by
  have hd : difference q u = (T - q • (1 : V →L[ℝ] V)) ∘ u := by
    ext n
    rw [difference_apply,h]
    rfl
  have he (k : ℕ) : (difference q ^ k) u = ((T - q • (1 : V →L[ℝ] V))^k) ∘ u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,difference_map,hd,pow_succ]
      rfl
  rw [Order,he,hT]
  rfl

theorem Order.discrete {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X} (hz : z ≠ 0) {r : ℝ} (hr : r ≠ 0) {G : X → V}
    (hT : (T - q • (1 : V →L[ℝ] V))^m = 0) (h : ∀ x, x ≠ 0 → G (r • x) = T (G x)) :
    Order q m (fun k => G (r^k • z)) := by
  refine Order.recurrence hT fun k => ?_
  rw [pow_succ',mul_smul,h _ (smul_ne_zero (pow_ne_zero _ hr) hz)]

theorem Order.normalized {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X} (hz : z ≠ 0) {r : ℝ} (hr : r ≠ 0) {G : X → V}
    (hT : (T - q • (1 : V →L[ℝ] V))^m = 0) (h : ∀ x, x ≠ 0 → G (r • x) = T (G x))
    (L : V →L[ℝ] W) :
    Order (r^3*q) m (fun k => (r^k)^3 • L (G (r^k • z))) := by
  have he (n : ℕ) : (r^n)^3 = (r^3)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  simp_rw [he]
  exact
    ((Order.discrete hz hr hT h).map L).weight (r^3)

theorem Order.sum {ι : Type*} {s : Finset ι} {U : ι → ℕ → V}
    (h : ∀ i ∈ s, Order q m (U i)) : Order q m (∑ i ∈ s, U i) :=
  (map_sum _ _ _).trans (Finset.sum_eq_zero fun i hi => h i hi)

end UniqueCFT.Rigidity.Ward
end
