module

public import UniqueCFT.Analysis.Rigidity.Velocity.CurrentRate
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the directional estimates in an orthonormal basis. The
total loss in angular accuracy depends only on the dimension,
independent of the number of vertices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ} {ε : ℝ}
    {ι : Type*} [Fintype ι]

theorem transport_basis (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i)
    (B : OrthonormalBasis ι ℝ E) (hε : 0 ≤ ε) (u : ι → ℕ → ℕ → E)
    (hu : ∀ r, ∀ i ≤ n, ∀ j ≤ n, 0 < transport (projected F p l b a (B r)) i j →
      ∃ k ≥ (1:ℝ), ‖u r i j-k • (p j-p i)‖ ≤ ε*‖p j-p i‖) :
    (1-(Fintype.card ι:ℝ)*ε)*(∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) ≤
      ∑ r, ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        transport (projected F p l b a (B r)) i j * ⟪B r,u r i j⟫ := by
  have hd :
      (∑ r, ∑ i ∈ range n, l i * ⟪B r,p (i+1)-p i⟫^2) =
        ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum,B.sum_sq_inner_right]
  have hh := sum_le_sum (s := univ) fun r _ =>
    transport_angle hl hℓ (B r) hε (u r) (hu r)
  simp only [hd,sum_add_distrib,B.orthonormal.1,one_pow,mul_one,sum_const,
    card_univ,nsmul_eq_mul] at hh
  rw [sub_mul,one_mul,mul_assoc,sub_le_iff_le_add]
  exact hh

theorem transport_work (hl : l n = 0) (B : OrthonormalBasis ι ℝ E) (U : ℕ → E) :
    ∑ r, ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      transport (projected F p l b a (B r)) i j * ⟪B r,U j-U i⟫ =
      -∑ i ∈ range (n+1), ⟪current F p l b a i,U i⟫ := by
  have he (r : ι) := transport_test (projected_zero (F := F) (p := p) (b := b) (a := a) hl
    (B r)) (fun i => -⟪B r,U i⟫)
  simp only [neg_sub_neg,← inner_sub_right,projected,mul_neg,sum_neg_distrib] at he
  simp only [he,sum_neg_distrib]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  simpa only [real_inner_comm (current F p l b a i)] using
    B.sum_inner_mul_inner (current F p l b a i) (U i)

end UniqueCFT.Rigidity.Velocity
end
