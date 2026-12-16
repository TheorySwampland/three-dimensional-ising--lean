module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellPath
public import UniqueCFT.Analysis.Rigidity.Velocity.Reversal
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation on a single path in the shell. Since the radial
condition is built into the velocity balls, only edge and gradient
multipliers occur. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Finset Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {p : ℕ → E} {n : ℕ} {ε η : ℝ} {S : Set E}

private def tests (F : E → ℝ) (p V : ℕ → E) (n : ℕ) (η : ℝ) :
    Fin n ⊕ Fin (n+1) → ℝ
  | .inl i => ⟪p (i.val+1)-p i.val,V (i.val+1)-V i.val⟫ -
      (1+η)*‖p (i.val+1)-p i.val‖^2
  | .inr i => fderiv ℝ F (p i.val) (V i.val) - fderiv ℝ F (p i.val) (p i.val)

private theorem tests_failure (h : ¬Path F ε η S n p) :
    ∀ t ∈ (fun V => tests F p V n η) '' available ε p, ¬ t ≤ 0 := by
  rintro _ ⟨V,hV,rfl⟩ ht
  refine h ⟨fun i => p i-V i,?_,?_⟩
  · intro i hi _
    refine ⟨?_,?_⟩
    · rw [sub_right_comm,sub_self,zero_sub,norm_neg]
      exact available_iff.mp hV i
    rw [map_sub]
    exact sub_nonneg.mpr (sub_nonpos.mp (ht (.inr ⟨i,Nat.lt_succ_of_le hi⟩)))
  intro i hi _ _
  have hb : ⟪p (i+1)-p i,V (i+1)-V i⟫ - (1+η)*‖p (i+1)-p i‖^2 ≤ 0 :=
    ht (.inl ⟨i,hi⟩)
  unfold Good
  rw [sub_sub_sub_comm,inner_sub_right,real_inner_self_eq_norm_sq]
  linarith only [hb]

private theorem continuous_tests (F : E → ℝ) (p : ℕ → E) (n : ℕ) (η : ℝ) :
    Continuous (fun V => tests F p V n η) := by
  refine continuous_pi fun i => ?_
  rcases i with i|i
  · exact ((continuous_const (y := p (i.val+1)-p i.val)).inner (𝕜 := ℝ)
      ((continuous_apply (i.val+1)).sub (continuous_apply i.val))).sub continuous_const
  exact ((fderiv ℝ F (p i.val)).continuous.comp (continuous_apply i.val)).sub continuous_const

private theorem convex_tests (F : E → ℝ) (p : ℕ → E) (n : ℕ) (η ε : ℝ) :
    Convex ℝ ((fun V => tests F p V n η) '' available ε p) := by
  rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ u v hu hv hs
  refine ⟨u • V + v • W,fun i => convex_closedBall (0:E) _ (hV i) (hW i) hu hv hs,?_⟩
  have sub_const (x y z a : ℝ) (he : z = u*x+v*y) : z-a = u*(x-a)+v*(y-a) := by
    rw [he]
    linarith only [congrArg (fun t => t*a) hs]
  funext i
  rcases i with i|i
  · simp only [tests,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply sub_const
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
    ring
  simp only [tests,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply sub_const
  simp only [map_add,map_smul,smul_eq_mul]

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

variable [FiniteDimensional ℝ E]

private theorem pairing (F : E → ℝ) (p V : ℕ → E) (w : Fin n ⊕ Fin (n+1) → ℝ) (η : ℝ) :
    let l := pad (fun i : Fin n => w (.inl i))
    let b := pad (fun i : Fin (n+1) => w (.inr i))
    (∑ i, w i * tests F p V n η i) =
      (∑ i ∈ range (n+1), ⟪force F p l b 0 i,V i⟫) -
      (∑ i ∈ range (n+1), ⟪force F p l b 0 i,p i⟫) -
      η*(∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) := by
  dsimp only
  simp only [Fintype.sum_sum_type,tests]
  rw [pad_sum (fun i : Fin n => w (.inl i)) (fun i =>
      ⟪p (i+1)-p i,V (i+1)-V i⟫ - (1+η)*‖p (i+1)-p i‖^2),
    pad_sum (fun i : Fin (n+1) => w (.inr i))
      (fun i => fderiv ℝ F (p i) (V i) - fderiv ℝ F (p i) (p i)),
    force_sum F p _ _ (pad_ge _ n le_rfl) V,
    force_sum F p _ _ (pad_ge _ n le_rfl) p]
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero,real_inner_self_eq_norm_sq,
    mul_sub,sum_sub_distrib,mul_left_comm _ (1+η),← mul_sum]
  ring

theorem path_dual (he : 0 ≤ ε) (h : ¬Path F ε η S n p) :
    ∃ l b : ℕ → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, n < i → b i = 0) ∧
      ε*defect F p l b 0 n + η*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) <
        -(∑ i ∈ range (n+1), ⟪force F p l b 0 i,p i⟫) := by
  have hk : IsCompact ((fun V => tests F p V n η) '' available ε p) :=
    (isCompact_pi_infinite (fun i => isCompact_closedBall (0:E) (ε*‖p i‖))).image
      (continuous_tests F p n η)
  obtain ⟨w,hw,hu⟩ := positive_separator (convex_tests F p n η ε) hk (tests_failure h)
  let l := pad (fun i : Fin n => w (.inl i))
  let b := pad (fun i : Fin (n+1) => w (.inr i))
  refine ⟨l,b,pad_nonneg (fun i => hw (.inl i)),pad_ge _,
    pad_nonneg (fun i => hw (.inr i)),fun i hi => pad_ge _ i hi,?_⟩
  obtain ⟨V,hV,hmin⟩ := force_min he p (force F p l b 0)
  have ht := hu _ ⟨V,available_iff.mpr hV,rfl⟩
  rw [pairing] at ht
  change 0 < (∑ i ∈ range (n+1), ⟪force F p l b 0 i,V i⟫) -
      (∑ i ∈ range (n+1), ⟪force F p l b 0 i,p i⟫) -
      η*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) at ht
  rw [hmin] at ht
  unfold defect
  linarith only [ht]

end UniqueCFT.Rigidity.Velocity.Shell
end
