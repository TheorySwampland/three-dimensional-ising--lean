module

public import UniqueCFT.Analysis.Rigidity.Velocity.Reversal
public import UniqueCFT.Analysis.Rigidity.Velocity.Threshold
public import UniqueCFT.Analysis.Rigidity.Velocity.Moment
import Mathlib.Tactic.Ring

/-! A bounded-size sample of the offending half-space. The sample
retains every affine test on that side, the total weighted derivative
norm, the sum of observed values, and the exact one-sided moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Cap (F : E → ℝ) (p : ℕ → E) (b : ℕ → ℝ) (n : ℕ) (e : E) where
  m : ℕ
  bound : m ≤ (Module.finrank ℝ E)^2 + Module.finrank ℝ E + 3
  j : Fin m → ℕ
  u : Fin m → ℝ
  index : ∀ k, j k ∈ upper p n e 0
  pos : ∀ k, 0 < u k
  sum : (∑ k, u k) = ∑ i ∈ upper p n e 0, b i
  values : (∑ k, u k * F (p (j k))) = ∑ i ∈ upper p n e 0, b i * F (p i)
  norm : (∑ k, u k * ‖fderiv ℝ F (p (j k))‖) =
    ∑ i ∈ upper p n e 0, b i * ‖fderiv ℝ F (p i)‖
  moment : ∀ (A : E →ₗ[ℝ] E) (v : E),
    (∑ k, u k * fderiv ℝ F (p (j k)) (A (p (j k)) + v)) =
      ∑ i ∈ upper p n e 0, b i * fderiv ℝ F (p i) (A (p i) + v)

variable {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ} {C : ℝ} {e : E}

theorem cap (F : E → ℝ) (p : ℕ → E) (b : ℕ → ℝ) (n : ℕ) (e : E)
    (hb : ∀ i, 0 ≤ b i) : Nonempty (Cap F p b n e) := by
  obtain ⟨m,hm,j,u,hj,hu,hs,hv,hn,he⟩ := compress_affine p
    (fun i => fderiv ℝ F (p i)) (fun i => F (p i)) (s := upper p n e 0) (fun i _ => hb i)
  exact ⟨m,hm,j,u,hj,hu,hs,hv,hn,he⟩

namespace Cap

variable (s : Cap F p b n e)

omit [FiniteDimensional ℝ E] in
theorem height (k : Fin s.m) : 0 < ⟪e,p (s.j k)⟫ := (mem_filter.mp (s.index k)).2

omit [FiniteDimensional ℝ E] in
theorem region {S : Set E} (hp : ∀ i ≤ n, p i ∈ S) (k : Fin s.m) : p (s.j k) ∈ S :=
  hp _ (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (s.index k)).1))

theorem constant (v : E) :
    (∑ k, s.u k * ⟪v,gradient F (p (s.j k))⟫) =
      ∑ i ∈ upper p n e 0, b i * ⟪v,gradient F (p i)⟫ := by
  simp only [real_inner_comm _ v,inner_gradient_left]
  simpa only [LinearMap.zero_apply,zero_add] using s.moment 0 v

theorem projection (v : E) (T : E →L[ℝ] ℝ) :
    (∑ k, s.u k * ⟪v,gradient F (p (s.j k))⟫ * T (p (s.j k))) =
      ∑ i ∈ upper p n e 0, b i * ⟪v,gradient F (p i)⟫ * T (p i) := by
  have h (x : E) : fderiv ℝ F x ((T.smulRight v).toLinearMap x + 0) =
      ⟪v,gradient F x⟫ * T x := by
    rw [add_zero,ContinuousLinearMap.coe_coe,ContinuousLinearMap.smulRight_apply,
      map_smul,smul_eq_mul,mul_comm,real_inner_comm _ v,inner_gradient_left]
  simpa only [h,← mul_assoc] using s.moment (T.smulRight v).toLinearMap 0

theorem reversal :
    (∑ k, s.u k * ⟪e,gradient F (p (s.j k))⟫ * ⟪e,p (s.j k)⟫) = side F p b n e := by
  have hh := s.projection e (innerSL ℝ e)
  simp only [innerSL_apply_apply] at hh
  rw [hh,upper,sum_filter,side]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_or_ge 0 ⟪e,p i⟫ with h|h
  · rw [ite_eq_left h,max_eq_right h.le]
  rw [ite_eq_right h.not_gt,max_eq_left h,mul_zero]

theorem oriented (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i) (he : ‖e‖ = 1) :
    (∑ k, s.u k * ⟪e,gradient F (p (s.j k))⟫) ≤
      ∑ i ∈ upper p n e 0, ‖force F p l b a i‖ := by
  rw [s.constant]
  exact threshold F p b a hl hℓ ha he le_rfl

end Cap

theorem sparse_reversal {S : Set E} (hC : (Module.finrank ℝ E : ℝ) ≤ C)
    (h : ¬Chain.Speed S F C) :
    ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ) (e : E) (s : Cap F p b n e),
      (∀ i ≤ n, p i ∈ S) ∧ (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧ ‖e‖ = 1 ∧
      C * defect F p l b a n < tension p l a n/2 ∧
      tension p l a n/(4*(Module.finrank ℝ E : ℝ)) <
        -(∑ k, s.u k * ⟪e,gradient F (p (s.j k))⟫ * ⟪e,p (s.j k)⟫) := by
  obtain ⟨n,p,l,b,a,e,hp,hl,hz,hb,ha,he,hd,hr⟩ := dual_reversal hC h
  obtain ⟨s⟩ := cap F p b n e hb
  exact ⟨n,p,l,b,a,e,s,hp,hl,hz,hb,ha,he,hd,by rwa [s.reversal]⟩

end UniqueCFT.Rigidity.Velocity
end
