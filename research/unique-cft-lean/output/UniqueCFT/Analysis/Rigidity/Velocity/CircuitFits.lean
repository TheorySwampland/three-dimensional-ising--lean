module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitAmount
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCurrent
public import UniqueCFT.Analysis.Rigidity.Velocity.Refine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Test the scalar amount of each balanced family on a separately
chosen admissible velocity. Only weighted vertices participate, and
the rate function can vary from one family to the next. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {ε : ℝ}
    {p : ℕ → E} {F : E → ℝ} {k : ℝ → ℝ} {C : ℝ}

def Fits (F : E → ℝ) (C ε : ℝ) (p : ℕ → E) (w : Fin (n+1) → ℝ) (k : ℝ → ℝ) : Prop :=
  ∃ U : Fin (n+1) → E, (∀ i, w i ≠ 0 → U i ∈ body F C (p i)) ∧
    ∀ i j, w i ≠ 0 → w j ≠ 0 →
      ‖(U j-U i)-k ‖p j-p i‖ • (p j-p i)‖ ≤ ε*‖p j-p i‖

variable [FiniteDimensional ℝ E] {l b a : ℕ → ℝ}

private theorem vertex_le (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i)
    (l : ℕ → ℝ) {i : ℕ} {u : E} (hu : u ∈ body F C (p i)) :
    a i * ‖p i‖^2 - C * (‖p i‖ * ‖force F p l b a i‖) ≤
      ⟪current F p l b a i,u⟫ := by
  have hd := (real_inner_le_norm (force F p l b a i) u).trans
    (mul_le_mul_of_nonneg_left hu.1 (norm_nonneg _))
  rw [current,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left]
  linarith only [hd,mul_le_mul_of_nonneg_left hu.2.1 (ha i),mul_nonneg (hb i) hu.2.2]

variable [Fintype ι]

theorem Fits.current_le (h : Fits F C ε p w k) (B : OrthonormalBasis ι ℝ E)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    (hJ : net (fun i : Fin (n+1) => current F p l b a i) w = 0) (hε : 0 ≤ ε) :
    let J := fun i : Fin (n+1) => current F p l b a i
    amount B p J w k + ∑ i, w i * (a i * ‖p i‖^2 - C * (‖p i‖ * ‖force F p l b a i‖)) ≤
      ε * Real.sqrt (Fintype.card ι) * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  intro J
  obtain ⟨U,hU,hh⟩ := h
  refine le_trans ?_ (abs_le.mp (amount_estimate B p hJ hε k U hh)).2
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  by_cases hi : w i = 0
  · rw [hi,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (vertex_le hb ha l (hU i hi)) (hw i)

theorem sum_current_le (B : OrthonormalBasis ι ℝ E) {m : ℕ}
    {u : Fin m → Fin (n+1) → ℝ} {κ : Fin m → ℝ → ℝ}
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (hu : ∀ j i, 0 ≤ u j i)
    (hs : ∀ i, ∑ j, u j i = 1)
    (hJ : ∀ j, net (fun i : Fin (n+1) => current F p l b a i) (u j) = 0)
    (hε : 0 ≤ ε) (hk : ∀ j, Fits F C ε p (u j) (κ j)) :
    let J := fun i : Fin (n+1) => current F p l b a i
    (∑ j, amount B p J (u j) (κ j)) + (∑ i ∈ range (n+1), a i * ‖p i‖^2) -
      C * defect F p l b a n ≤ ε * Real.sqrt (Fintype.card ι) *
        ∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j) := by
  intro J
  have hh := sum_le_sum (s := univ) fun j _ =>
    (hk j).current_le B hb ha (hu j) (hJ j) hε
  rw [sum_add_distrib,←mul_sum] at hh
  rw [add_sub_assoc,defect,mul_sum,←sum_sub_distrib,←Fin.sum_univ_eq_sum_range]
  refine le_trans (le_of_eq (congrArg (_ + ·) ?_)) hh
  rw [sum_comm (s := (univ : Finset (Fin m)))]
  simp only [←sum_mul,hs,one_mul]

end UniqueCFT.Rigidity.Velocity.Circuit
end
