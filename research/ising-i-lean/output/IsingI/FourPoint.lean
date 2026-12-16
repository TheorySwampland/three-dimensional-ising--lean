module

public import IsingI.FourPoint.Limit

/-! The fixed-endpoint lower bound in terms of a local bubble sum.
The window may be empty and the four labelled sites may coincide. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open FourPoint

private theorem orders_bound (ν : CriticalState) (z : Fin 4 → Site)
    (u : Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i) (x y : Site)
    (hx : ∀ i, spinCorrelation ν (x - z i) ≤ u i)
    (hy : ∀ i, spinCorrelation ν (y - z i) ≤ u i) :
    pairing (orders (fun i j => spinCorrelation ν (j - i)) x y) (z 0) (z 1) (z 2) (z 3)
      ≤ 12 * ∏ i, u i := by
  let G (i j : Site) := spinCorrelation ν (j - i)
  have h (i j : Fin 4) :
      0 ≤ orders G x y (z i) (z j) ∧ orders G x y (z i) (z j) ≤ 2 * u i * u j := by
    have hp (a b : Site) : 0 ≤ G a b := ν.spinCorrelation_nonneg _
    refine ⟨add_nonneg (mul_nonneg (hp _ _) (hp _ _)) (mul_nonneg (hp _ _) (hp _ _)), ?_⟩
    refine (add_le_add (mul_le_mul (hx i) (hy j) (hp _ _) (hu i))
      (mul_le_mul (hy i) (hx j) (hp _ _) (hu i))).trans_eq ?_
    ring
  have h' (i j k l : Fin 4) :=
    mul_le_mul (h i j).2 (h k l).2 (h k l).1 ((h i j).1.trans (h i j).2)
  refine (add_le_add (add_le_add (h' 0 1 2 3) (h' 0 2 1 3)) (h' 0 3 1 2)).trans_eq ?_
  rw [Fin.prod_univ_four]
  ring

/-- A window bound with separate upper and lower scales for each labelled
endpoint. In particular the distances to the window need not be comparable
between different labels. -/
theorem lattice_bubble_prod (ν : CriticalState) (z : Fin 4 → Site) (S : Finset Site)
    (l u : Fin 4 → ℝ) (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, 0 ≤ u i)
    (hlo : ∀ i, ∀ x ∈ S, l i ≤ spinCorrelation ν (x - z i))
    (hhi : ∀ i, ∀ x ∈ S, spinCorrelation ν (x - z i) ≤ u i) :
    ((S.card : ℝ) * ∏ i, l i) ^ 2 ≤ 9 * spinDeficit ν z * (∏ i, u i) *
      (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y - x) ^ 2) := by
  let G (i j : Site) := spinCorrelation ν (j - i)
  have h₀ : 0 ≤ (S.card : ℝ) * ∏ i, l i :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => hl i)
  have h₁ : (S.card : ℝ) * ∏ i, l i ≤
      ∑ x ∈ S, (1 : ℝ) * arms G (z 0) (z 1) (z 2) (z 3) x := by
    calc
      _ = ∑ _x ∈ S, ∏ i, l i := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [one_mul]
        exact (Finset.prod_le_prod₀ (fun i _ => hl i) (fun i _ => hlo i x hx)).trans_eq
          (Fin.prod_univ_four (fun i => G (z i) x))
  have h₂ : bubbleForm G S (fun _ => 1) (z 0) (z 1) (z 2) (z 3) ≤
      (12 * ∏ i, u i) * ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2 := by
    unfold bubbleForm
    simp only [Finset.mul_sum, one_mul]
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    refine (mul_le_mul_of_nonneg_left
      (orders_bound ν z u hu x y (fun i => hhi i x hx) (fun i => hhi i y hy))
      (sq_nonneg (G x y))).trans_eq (mul_comm _ _)
  have h₃ := lattice_weighted ν z S (fun _ => 1) (fun _ _ => zero_le_one)
  refine ((sq_le_sq₀ h₀ (h₀.trans h₁)).mpr h₁).trans (h₃.trans ?_)
  refine (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num)
    (div_nonneg (spinDeficit_nonneg ν z) (by norm_num)))).trans_eq ?_
  unfold G
  ring

/-- Common bounds at the four endpoints, with no distinctness assumption. -/
theorem lattice_bubble (ν : CriticalState) (z : Fin 4 → Site) (S : Finset Site)
    (l u : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlo : ∀ i, ∀ x ∈ S, l ≤ spinCorrelation ν (x - z i))
    (hhi : ∀ i, ∀ x ∈ S, spinCorrelation ν (x - z i) ≤ u) :
    ((S.card : ℝ) * l ^ 4) ^ 2 ≤ 9 * spinDeficit ν z * u ^ 4 *
      (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y - x) ^ 2) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    lattice_bubble_prod ν z S (fun _ => l) (fun _ => u) (fun _ => hl) (fun _ => hu) hlo hhi

theorem hasLatticeBubble (ν : CriticalState) : HasLatticeBubble ν := lattice_bubble ν

end IsingI
end
