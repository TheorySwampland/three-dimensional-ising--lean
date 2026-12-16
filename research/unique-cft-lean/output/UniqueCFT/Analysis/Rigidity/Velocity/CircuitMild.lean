module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitFits
public import UniqueCFT.Analysis.Rigidity.Velocity.MildUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine the small-family angular allowance with the available
edge energy at a dual obstruction. Rates may depend on the family,
the path and the multipliers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {ε : ℝ}
    [FiniteDimensional ℝ E] [Fintype ι] {S : Set E} {F : E → ℝ} {C K : ℝ}

open Metric

theorem mild (B : OrthonormalBasis ι ℝ E) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (_hK : 0 ≤ K) (he : ε * Real.sqrt (Fintype.card ι) * K ≤ 1/8)
    (h : ∀ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ S) →
      (∀ i, 0 ≤ l i) → l n = 0 → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ a i) →
      let J := fun i : Fin (n+1) => Velocity.current F p l b a i
      let E₀ := ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ) (k : Fin m → ℝ → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, net J (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤ K*E₀ ∧
        (∀ j, Fits F C ε p (u j) (k j)) ∧ -E₀/8 ≤ ∑ j, amount B p J (u j) (k j)) :
    Chain.MildSpeed S F C := by
  by_contra hf
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hr,hd⟩ := mild_unit hC hf
  obtain ⟨m,u,k,hu,hs,hJ,hcost,hfit,hk⟩ := h n p l b a hp hℓ (hl n le_rfl) hb ha
  have hE : 0 ≤ ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  have hi := (sum_current_le B hb ha hu hs hJ hε hfit).trans
    (mul_le_mul_of_nonneg_left hcost (by positivity))
  rw [hr,←mul_assoc (ε * Real.sqrt _)] at hi
  have hh := hi.trans (mul_le_mul_of_nonneg_right he hE)
  linarith only [hh,hk,hd]

theorem Sparse.mild (hs : Sparse E) (B : OrthonormalBasis ι ℝ E)
    (h : ∀ (N : ℕ) (K : ℝ), 0 ≤ K → ∀ ε > (0:ℝ),
      ∃ C > (0:ℝ), ∃ r > (0:ℝ),
        ∀ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ closedBall 0 r) →
        (∀ i, 0 ≤ l i) → l n = 0 → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ a i) →
        let J := fun i : Fin (n+1) => Velocity.current F p l b a i
        let E₀ := ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2
        ∀ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
          (∀ j i, 0 ≤ u j i) → (∀ i, ∑ j, u j i = 1) → (∀ j, size (u j) ≤ N) →
          (∀ j, net J (u j) = 0) →
          (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤ K*E₀ →
          ∃ k : Fin m → ℝ → ℝ, (∀ j, Fits F C ε p (u j) (k j)) ∧
            -E₀/8 ≤ ∑ j, amount B p J (u j) (k j)) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), Chain.MildSpeed (closedBall 0 r) F C := by
  obtain ⟨N,K,hK,h₁⟩ := hs.current
  let H := Real.sqrt (Fintype.card ι) * K
  have hh : 0 ≤ H := by unfold H; positivity
  let ε := ((1:ℝ)/8)/(H+1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * Real.sqrt (Fintype.card ι) * K ≤ 1/8 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : H ≤ H+1) hε.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : H+1 ≠ 0))
  obtain ⟨C,hC,r,hr,h₂⟩ := h N K hK ε hε
  refine ⟨C,hC,r,hr,Circuit.mild B hC.le hε.le hK he ?_⟩
  intro n p l b a hp hℓ hl hb ha J E₀
  obtain ⟨m,u,hu,hv,hsize,hJ,hcost⟩ := h₁ F p l b a n hl hℓ
  obtain ⟨k,hk⟩ := h₂ n p l b a hp hℓ hl hb ha m u hu hv hsize hJ hcost
  exact ⟨m,u,k,hu,hv,hJ,hcost,hk⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
