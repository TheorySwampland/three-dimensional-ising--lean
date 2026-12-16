module

public import UniqueCFT.Analysis.Rigidity.Velocity.Reversal
public import UniqueCFT.Analysis.Rigidity.Chain.Relax
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The relaxed edge allowance gives the stronger dual obstruction
in which the edge energy and the force defect have a common upper
bound in terms of the radial multipliers alone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {C : ℝ} {F : E → ℝ} {n : ℕ}

private def mildChecks (F : E → ℝ) (p V : ℕ → E) (n : ℕ) : Tests n → ℝ
  | .inl i => ⟪p (i.val+1)-p i.val,V (i.val+1)-V i.val⟫ + (-(‖p (i.val+1)-p i.val‖^2/4))
  | .inr (.inl i) => fderiv ℝ F (p i.val) (V i.val)
  | .inr (.inr i) => ⟪p i.val,V i.val⟫ + ‖p i.val‖^2/2

private theorem mildFailure (h : ¬Chain.MildSpeed S F C) :
    ∃ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) ∧
      ∀ a ∈ (fun V => mildChecks F p V n) '' available C p, ¬ a ≤ 0 := by
  by_contra! hn
  apply h
  intro n p hp
  obtain ⟨_,⟨V,hV,rfl⟩,hc⟩ := hn n p hp
  refine ⟨V,fun i hi => ⟨available_iff.mp hV i,?_,hc (.inr (.inl ⟨i,Nat.lt_succ_of_le hi⟩))⟩,?_⟩
  · have hr : ⟪p i,V i⟫ + ‖p i‖^2/2 ≤ 0 := hc (.inr (.inr ⟨i,Nat.lt_succ_of_le hi⟩))
    linarith only [hr]
  intro i hi
  have he : ⟪p (i+1)-p i,V (i+1)-V i⟫ + (-(‖p (i+1)-p i‖^2/4)) ≤ 0 := hc (.inl ⟨i,hi⟩)
  linarith only [he]

private theorem mildChecks_continuous (F : E → ℝ) (p : ℕ → E) (n : ℕ) :
    Continuous (fun V => mildChecks F p V n) := by
  refine continuous_pi fun i => ?_
  rcases i with i|i|i
  · exact ((continuous_const (y := p (i.val+1)-p i.val)).inner (𝕜 := ℝ)
      ((continuous_apply (i.val+1)).sub (continuous_apply i.val))).add continuous_const
  · exact (fderiv ℝ F (p i.val)).continuous.comp (continuous_apply i.val)
  exact ((continuous_const (y := p i.val)).inner (𝕜 := ℝ)
    (continuous_apply i.val)).add continuous_const

private theorem mildChecks_convex (F : E → ℝ) (p : ℕ → E) (n : ℕ) (C : ℝ) :
    Convex ℝ ((fun V => mildChecks F p V n) '' available C p) := by
  rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ u v hu hv hs
  refine ⟨u • V + v • W,fun i => convex_closedBall (0:E) _ (hV i) (hW i) hu hv hs,?_⟩
  have add_const (x y z a : ℝ) (he : z = u*x+v*y) : z + a = u*(x+a)+v*(y+a) := by
    rw [he]
    linarith only [congrArg (fun t => t*a) hs]
  funext i
  rcases i with i|i|i
  · simp only [mildChecks,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply add_const
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
    ring
  · simp only [mildChecks,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  simp only [mildChecks,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply add_const
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]

private theorem mildChecks_compact [FiniteDimensional ℝ E] (F : E → ℝ) (p : ℕ → E) (n : ℕ) (C : ℝ) :
    IsCompact ((fun V => mildChecks F p V n) '' available C p) :=
  (isCompact_pi_infinite (fun i => isCompact_closedBall (0:E) (C*‖p i‖))).image
    (mildChecks_continuous F p n)

variable [FiniteDimensional ℝ E]

private def pad (w : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then w ⟨i,h⟩ else 0

private theorem pad_nonneg {w : Fin n → ℝ} (h : ∀ i, 0 ≤ w i) (i : ℕ) : 0 ≤ pad w i := by
  rw [pad]
  split
  · exact h _
  exact le_rfl

private theorem pad_ge (w : Fin n → ℝ) (i : ℕ) (hi : n ≤ i) : pad w i = 0 :=
  dite_eq_right (not_lt.mpr hi)

private theorem pad_sum (w : Fin n → ℝ) (f : ℕ → ℝ) :
    (∑ i : Fin n, w i * f i.val) = ∑ i ∈ range n, pad w i * f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [pad]

private theorem pairing (F : E → ℝ) (p V : ℕ → E) (w : Tests n → ℝ) :
    let l := pad (fun i : Fin n => w (.inl i))
    let b := pad (fun i : Fin (n+1) => w (.inr (.inl i)))
    let a := pad (fun i : Fin (n+1) => w (.inr (.inr i)))
    (∑ i, w i * mildChecks F p V n i) =
      (∑ i ∈ range (n+1), ⟪force F p l b a i,V i⟫) +
      (∑ i ∈ range (n+1), a i * ‖p i‖^2)/2 -
      (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2)/4 := by
  dsimp only
  simp only [Fintype.sum_sum_type,mildChecks]
  rw [pad_sum (fun i : Fin n => w (.inl i)) (fun i =>
      ⟪p (i+1)-p i,V (i+1)-V i⟫ + (-(‖p (i+1)-p i‖^2/4))),
    pad_sum (fun i : Fin (n+1) => w (.inr (.inl i))) (fun i => fderiv ℝ F (p i) (V i)),
    pad_sum (fun i : Fin (n+1) => w (.inr (.inr i))) (fun i => ⟪p i,V i⟫ + ‖p i‖^2/2),
    force_sum F p _ _ (pad_ge _ n le_rfl) V]
  simp only [mul_add,mul_neg,sum_neg_distrib,← mul_div_assoc,sum_add_distrib,← sum_div]
  ring

theorem mild_dual (hC : 0 ≤ C) (h : ¬Chain.MildSpeed S F C) :
    ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ S) ∧
      (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
      C * defect F p l b a n + (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2)/4 <
        (∑ i ∈ range (n+1), a i * ‖p i‖^2)/2 := by
  obtain ⟨m,p,hp,he⟩ := mildFailure h
  obtain ⟨w,hw,hu⟩ := positive_separator (mildChecks_convex F p m C) (mildChecks_compact F p m C) he
  let l := pad (fun i : Fin m => w (.inl i))
  let b := pad (fun i : Fin (m+1) => w (.inr (.inl i)))
  let a := pad (fun i : Fin (m+1) => w (.inr (.inr i)))
  refine ⟨m,p,l,b,a,hp,pad_nonneg (fun i => hw (.inl i)),pad_ge _,
    pad_nonneg (fun i => hw (.inr (.inl i))),pad_nonneg (fun i => hw (.inr (.inr i))),?_⟩
  obtain ⟨V,hV,hmin⟩ := force_min hC p (force F p l b a)
  have ht := hu _ ⟨V,available_iff.mpr hV,rfl⟩
  rw [pairing] at ht
  change 0 < (∑ i ∈ range (m+1), ⟪force F p l b a i,V i⟫) +
    (∑ i ∈ range (m+1), a i * ‖p i‖^2)/2 -
    (∑ i ∈ range m, l i * ‖p (i+1)-p i‖^2)/4 at ht
  rw [hmin] at ht
  unfold defect
  linarith only [ht]

end UniqueCFT.Rigidity.Velocity
end
