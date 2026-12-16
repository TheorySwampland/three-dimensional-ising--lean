module

public import UniqueCFT.Analysis.Rigidity.Velocity.Reversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lipschitz tests of a dual obstruction only see its edge and
radial energies and the force defect. The number of vertices does
not enter the bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ} {C L : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem test_bound {d V : ℕ → E} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hV : ∀ i < n, ‖V i‖ ≤ L*‖d i‖) :
    |∑ i ∈ range n, w i * ⟪d i,V i⟫| ≤ L * ∑ i ∈ range n, w i * ‖d i‖^2 := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_of_nonneg (hw i)]
  calc
    _ ≤ w i * (‖d i‖ * (L*‖d i‖)) := mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hV i (mem_range.mp hi)) (norm_nonneg _))) (hw i)
    _ = _ := by ring

theorem dual_energy (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i)
    (V : ℕ → E) (hV : ∀ i ≤ n, ‖V i‖ ≤ L*‖p i‖)
    (hd : ∀ i < n, ‖V (i+1)-V i‖ ≤ L*‖p (i+1)-p i‖) :
    |∑ i ∈ range (n+1), b i * fderiv ℝ F (p i) (V i)| ≤
      L * (defect F p l b a n + tension p l a n) := by
  have h₁ : |∑ i ∈ range (n+1), ⟪force F p l b a i,V i⟫| ≤ L * defect F p l b a n := by
    rw [defect,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    have ht := hV i (Nat.le_of_lt_succ (mem_range.mp hi))
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring)
  have h₂ := test_bound (d := fun i => p (i+1)-p i) (V := fun i => V (i+1)-V i)
    (n := n) hℓ hd
  have h₃ := test_bound (d := p) (V := V) (n := n+1) ha
    (fun i hi => hV i (Nat.le_of_lt_succ hi))
  rw [force_sum F p b a hl V,abs_le] at h₁
  rw [abs_le] at h₂ h₃
  rw [abs_le,tension,mul_add,mul_add]
  constructor
  · linarith only [h₁.1,h₂.2,h₃.2]
  linarith only [h₁.2,h₂.1,h₃.1]

theorem dual_lipschitz (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i)
    (hC : 1 ≤ C) (hu : (∑ i ∈ range (n+1), a i * ‖p i‖^2) = 1)
    (he : C * defect F p l b a n + (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2)/4 < 1/2)
    (hL : 0 ≤ L) (V : ℕ → E) (hV : ∀ i ≤ n, ‖V i‖ ≤ L*‖p i‖)
    (hd : ∀ i < n, ‖V (i+1)-V i‖ ≤ L*‖p (i+1)-p i‖) :
    |∑ i ∈ range (n+1), b i * fderiv ℝ F (p i) (V i)| ≤ 4*L := by
  have hn : 0 ≤ defect F p l b a n := defect_nonneg
  have ht : defect F p l b a n + tension p l a n ≤ 4 := by
    rw [tension,hu]
    linarith only [he,hn,mul_le_mul_of_nonneg_right hC hn]
  rw [mul_comm 4]
  exact (dual_energy hl hℓ ha V hV hd).trans (mul_le_mul_of_nonneg_left ht hL)

theorem dual_lipschitzOn (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i)
    (hC : 1 ≤ C) (hu : (∑ i ∈ range (n+1), a i * ‖p i‖^2) = 1)
    (he : C * defect F p l b a n + (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2)/4 < 1/2)
    {S : Set E} {K : ℝ≥0} {w : E → E} (h₀ : 0 ∈ S) (hp : ∀ i ≤ n, p i ∈ S)
    (hw : w 0 = 0) (hk : LipschitzOnWith K w S) :
    |∑ i ∈ range (n+1), b i * fderiv ℝ F (p i) (w (p i))| ≤ 4*(K:ℝ) := by
  refine dual_lipschitz hl hℓ ha hC hu he K.coe_nonneg (fun i => w (p i)) ?_ ?_
  · intro i hi
    simpa only [hw,dist_zero_right] using hk.dist_le_mul _ (hp i hi) _ h₀
  intro i hi
  simpa only [dist_eq_norm] using hk.dist_le_mul _ (hp (i+1) hi) _ (hp i hi.le)

end UniqueCFT.Rigidity.Velocity
end
