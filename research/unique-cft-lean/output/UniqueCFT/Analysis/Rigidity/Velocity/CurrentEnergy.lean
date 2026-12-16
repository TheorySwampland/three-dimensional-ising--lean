module

public import UniqueCFT.Analysis.Rigidity.Velocity.Current
public import UniqueCFT.Analysis.Rigidity.Velocity.TransportCost
import Mathlib.Tactic.Ring

/-! A directional transport of the vertex forces. Its cost is
bounded by the full edge energy, while its signed first moment
equals exactly the energy projected on the test direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ} {ε : ℝ}

def projected (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (e : E) (i : ℕ) :=
  ⟪e,current F p l b a i⟫

theorem projected_zero (hl : l n = 0) (e : E) :
    ∑ i ∈ range (n+1), projected F p l b a e i = 0 := by
  simp only [projected,←inner_sum,current_zero F p b a hl,inner_zero_right]

theorem projected_cost (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i) (e : E) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      transport (projected F p l b a e) i j * ‖p i-p j‖ ≤
      ‖e‖ * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 := by
  refine (transport_chord (projected_zero hl e) p).trans ?_
  rw [← fare_current F p b a hℓ]
  simpa only [projected,mul_comm] using fare_projection p (current F p l b a) n e

theorem projected_test (hl : l n = 0) (e : E) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), projected F p l b a e i * f i =
      -∑ i ∈ range n, l i * ⟪e,p (i+1)-p i⟫ * (f (i+1)-f i) := by
  let q := fun k => ∑ j ∈ range k, projected F p l b a e j
  have ht (i : ℕ) :
      projected F p l b a e i * f i + q (i+1) * (f (i+1)-f i) =
      q (i+1)*f (i+1) - q i * f i := by
    rw [show q (i+1) = q i + projected F p l b a e i from sum_range_succ _ _]
    ring
  have he (i : ℕ) : q (i+1) = l i * ⟪e,p (i+1)-p i⟫ := by
    simp only [q,projected,←inner_sum,current_sum,real_inner_smul_right]
  have hz : q (n+1) = 0 := projected_zero hl e
  have hh := sum_congr (s₁ := range (n+1)) rfl (fun i _ => ht i)
  rw [sum_add_distrib,sum_range_sub (fun i => q i * f i),
    show q 0 = 0 by simp [q],hz,zero_mul,zero_mul,sub_zero,
    sum_range_succ (fun i => q (i+1) * (f (i+1)-f i)),hz,zero_mul,add_zero] at hh
  simp only [he] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem transport_energy (hl : l n = 0) (e : E) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      transport (projected F p l b a e) i j * ⟪e,p j-p i⟫ =
      ∑ i ∈ range n, l i * ⟪e,p (i+1)-p i⟫^2 := by
  have ht := transport_test (projected_zero (F := F) (p := p) (b := b) (a := a) hl e)
    (fun i => ⟪e,p i⟫)
  rw [projected_test hl e] at ht
  have hh := congrArg Neg.neg ht
  simpa only [neg_neg,←sum_neg_distrib,←mul_neg,←inner_neg_right,neg_sub,←inner_sub_right,sq,mul_assoc] using hh

end UniqueCFT.Rigidity.Velocity
end
