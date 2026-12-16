module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitEdgeAmount
public import UniqueCFT.Analysis.Rigidity.Velocity.MildUnit
import Mathlib.Tactic.Positivity

/-! A failed motion would force strictly negative total logarithmic
work for every compression with the prescribed support and cost
bounds. The radius is chosen before the length of the path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Metric Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {F : E → ℝ} {K : ℝ}

theorem negative_work (B : OrthonormalBasis ι ℝ E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (N : ℕ) (hK : 0 ≤ K) :
    ∃ R > (0:ℝ), ∀ S ⊆ closedBall (0:E) R, ¬Chain.MildSpeed S F 3 →
      ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ),
        (∀ i ≤ n, p i ∈ S) ∧ (∀ i, 0 ≤ l i) ∧ l n = 0 ∧
        (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
        (∑ i ∈ range (n+1), a i * ‖p i‖^2) = 1 ∧
        let J := fun i : Fin (n+1) => current F p l b a i
        let T := ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2
        3 * defect F p l b a n + T/4 < 1/2 ∧
        ∀ {m : ℕ} (u : Fin m → Fin (n+1) → ℝ), (∀ j i, 0 ≤ u j i) →
          (∀ i, ∑ j, u j i = 1) → (∀ j, size (u j) ≤ N) → (∀ j, net J (u j) = 0) →
          (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤ K*T →
          (∑ j, edgeAmount B p J (u j) logRate) < -1/2 - T/8 := by
  let H := Real.sqrt (Fintype.card ι)*K
  have hh : 0 ≤ H := by unfold H; positivity
  let ε := ((1:ℝ)/8)/(H+1)
  have hε : 0 < ε := by unfold ε; positivity
  have h₀ : ε*H ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : H ≤ H+1) hε.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : H+1 ≠ 0))
  obtain ⟨R,hR,h⟩ := global_fits hF hz hn N hε
  refine ⟨R,hR,?_⟩
  intro S hS hbad
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hr,hd⟩ := mild_unit (by norm_num : (0:ℝ) ≤ 3) hbad
  refine ⟨n,p,l,b,a,hp,hℓ,hl n le_rfl,hb,ha,hr,hd,?_⟩
  intro m u hu hs hsize hnet hc
  have ht := (sum_edge_current_le B hb ha hu hs hnet (by norm_num : (1:ℝ) ≤ 3) hε.le
    (fun j => h (fun i hi => hS (hp i hi)) (hsize j))).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [hr,←mul_assoc (ε * Real.sqrt _),mul_assoc ε _ K] at ht
  have hT : 0 ≤ ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  linarith only [hd,ht.trans (mul_le_mul_of_nonneg_right h₀ hT)]

def LogCompression (B : OrthonormalBasis ι ℝ E) : Prop :=
  ∃ N : ℕ, ∃ K ≥ (0:ℝ), ∃ R > (0:ℝ),
    ∀ (n : ℕ) (p J : ℕ → E) (l : ℕ → ℝ),
      (∀ i ≤ n, p i ∈ closedBall 0 R) → (∀ i, 0 ≤ l i) → l n = 0 →
      (∀ i, (∑ j ∈ range (i+1), J j) = l i • (p (i+1)-p i)) →
      let v := fun i : Fin (n+1) => J i
      let T := ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ), (∀ j i, 0 ≤ u j i) ∧
        (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧ (∀ j, net v (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val v (u j)) ≤ K*T ∧
        -T/8 ≤ ∑ j, edgeAmount B p v (u j) logRate

theorem LogCompression.mild {B : OrthonormalBasis ι ℝ E} (hc : LogCompression B)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ r > (0:ℝ), Chain.MildSpeed (closedBall (0:E) r) F 3 := by
  obtain ⟨N,K,hK,R,hR,h⟩ := hc
  obtain ⟨r,hr,hbad⟩ := negative_work B hF hz hn N hK
  refine ⟨min r R,lt_min hr hR,?_⟩
  by_contra h₀
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,_,_,_,_,hneg⟩ :=
    hbad _ (closedBall_subset_closedBall (min_le_left _ _)) h₀
  obtain ⟨_,u,hu,hs,hsize,hnet,hcost,he⟩ := h n p (current F p l b a) l
    (fun i hi => closedBall_subset_closedBall (min_le_right _ _) (hp i hi))
    hℓ hl (current_sum F p l b a)
  exact (hneg u hu hs hsize hnet hcost).not_ge (le_trans (by linarith) he)

end UniqueCFT.Rigidity.Velocity.Circuit
end
