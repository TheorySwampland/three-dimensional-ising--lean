module

public import UniqueCFT.Analysis.Rigidity.Velocity.CurrentEnergy
public import UniqueCFT.Analysis.Rigidity.Velocity.CurrentOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Distinct rates may be used on every transported parcel. Every
parcel has positive directed displacement, so increasing any rate
only improves the projected energy inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ} {ε : ℝ}

theorem transport_rate (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i) (e : E) (k : ℕ → ℕ → ℝ)
    (hk : ∀ i ≤ n, ∀ j ≤ n, 0 < transport (projected F p l b a e) i j → 1 ≤ k i j) :
    ∑ i ∈ range n, l i * ⟪e,p (i+1)-p i⟫^2 ≤
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        transport (projected F p l b a e) i j * k i j * ⟪e,p j-p i⟫ := by
  rw [←transport_energy (F := F) (b := b) (a := a) hl e]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rcases (transport_nonneg (projected F p l b a e) i j).eq_or_lt with h|h
  · simp only [←h,zero_mul,le_refl]
  have he := transport_positive (F := F) (b := b) (a := a) (p := p) (e := e) hℓ h
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h.le
    (hk i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj)) h)) he.le

omit [FiniteDimensional ℝ E] in
private theorem pair_angle {e d u : E} (he : 0 < ⟪e,d⟫)
    (hu : ∃ k ≥ (1:ℝ), ‖u-k • d‖ ≤ ε*‖d‖) :
    ⟪e,d⟫ ≤ ⟪e,u⟫ + ε*‖e‖*‖d‖ := by
  obtain ⟨k,hk,hu⟩ := hu
  have h := (abs_real_inner_le_norm e _).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  rw [inner_sub_right,real_inner_smul_right] at h
  linarith only [(abs_le.mp h).1,le_mul_of_one_le_left he.le hk]

theorem transport_angle (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i) (e : E) (hε : 0 ≤ ε)
    (u : ℕ → ℕ → E)
    (hu : ∀ i ≤ n, ∀ j ≤ n, 0 < transport (projected F p l b a e) i j →
      ∃ k ≥ (1:ℝ), ‖u i j-k • (p j-p i)‖ ≤ ε*‖p j-p i‖) :
    ∑ i ∈ range n, l i * ⟪e,p (i+1)-p i⟫^2 ≤
      (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        transport (projected F p l b a e) i j * ⟪e,u i j⟫) +
        ε*‖e‖^2*(∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) := by
  have hc := mul_le_mul_of_nonneg_left
    (projected_cost (F := F) (b := b) (a := a) (p := p) hl hℓ e)
    (by positivity : 0 ≤ ε*‖e‖)
  rw [←mul_assoc (ε*‖e‖) ‖e‖,mul_assoc ε ‖e‖ ‖e‖,←sq] at hc
  refine le_trans ?_ (add_le_add le_rfl hc)
  rw [←transport_energy (F := F) (b := b) (a := a) hl e,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rcases (transport_nonneg (projected F p l b a e) i j).eq_or_lt with h|h
  · simp only [←h,zero_mul,mul_zero,add_zero,le_refl]
  have he := transport_positive (F := F) (b := b) (a := a) (p := p) (e := e) hℓ h
  have hv := pair_angle he
    (hu i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj)) h)
  rw [norm_sub_rev (p i),mul_left_comm (ε*‖e‖),←mul_add]
  exact mul_le_mul_of_nonneg_left hv h.le

end UniqueCFT.Rigidity.Velocity
end
