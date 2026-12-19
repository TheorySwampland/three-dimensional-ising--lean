module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A polynomial approximation of a Gram kernel bounds finite differences
of the vectors themselves. Only a finite square of kernel values is used. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem diff_norm {Y : Type*} [NormedAddCommGroup Y]
    (f : X → Y) (h x : X) (n : ℕ) (B : ℝ)
    (hf : ∀ k : ℕ, k ≤ n → ‖f (x + k • h)‖ ≤ B) :
    ‖(fwdDiff h)^[n] f x‖ ≤ 2 ^ n * B := by
  induction n generalizing x with
  | zero => simpa using hf 0 le_rfl
  | succ n ih =>
    have hl := ih x fun k hk => hf k (Nat.le_succ_of_le hk)
    have hr := ih (x + h) fun k hk => by
      rw [add_right_comm, add_assoc, ← succ_nsmul]
      exact hf (k+1) (Nat.succ_le_succ hk)
    rw [Function.iterate_succ_apply']
    exact (norm_sub_le _ _).trans ((add_le_add hr hl).trans_eq (by ring))

private theorem diff_inner (v : X → H) (x y h : X) (m n : ℕ) :
    ⟪(fwdDiff h)^[m] v x, (fwdDiff h)^[n] v y⟫_ℂ =
      (fwdDiff (h, (0 : X)))^[m]
        ((fwdDiff ((0 : X), h))^[n] (fun z : X × X => ⟪v z.1,v z.2⟫_ℂ)) (x,y) := by
  induction m generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [fwdDiff, inner_sub_right, Prod.mk_add_mk, add_zero]
      exact congrArg₂ (· - ·) (ih (y+h)) (ih y)
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff, inner_sub_left, Prod.mk_add_mk, add_zero]
    exact congrArg₂ (· - ·) (ih (x+h)) (ih x)

/-- The n-th forward difference is exponentially small if the Gram
kernel on the grid admits a suitably accurate polynomial approximation. -/
theorem diff_bound (v : X → H) (x h : X) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (P : X × X → ℂ) (hP : ∀ z, (fwdDiff ((0 : X),h))^[n] P z = 0)
    (hb : ∀ i : ℕ, i ≤ n → ∀ j : ℕ, j ≤ n →
      ‖⟪v (x + i • h), v (x + j • h)⟫_ℂ - P (x + i • h, x + j • h)‖ ≤
        C * (1 / 256 : ℝ) ^ n) :
    ‖(fwdDiff h)^[n] v x‖ ≤ Real.sqrt C * (1 / 8 : ℝ) ^ n := by
  let K := fun z : X × X => ⟪v z.1, v z.2⟫_ℂ
  have he : (fwdDiff ((0 : X),h))^[n] K = (fwdDiff ((0 : X),h))^[n] (K - P) := by
    have hz : (fwdDiff ((0 : X),h))^[n] P = 0 := funext hP
    have h₁ := fwdDiff_iter_add ((0 : X),h) (K-P) P n
    rwa [sub_add_cancel, hz, add_zero] at h₁
  have hsq (u : H) : ‖u‖ ^ 2 = ‖⟪u,u⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsq, diff_inner, show (fun z : X × X => ⟪v z.1, v z.2⟫_ℂ) = K from rfl, he]
  have hs : (Real.sqrt C * (1 / 8 : ℝ) ^ n) ^ 2 =
      2 ^ n * (2 ^ n * (C * (1 / 256 : ℝ) ^ n)) := by
    rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm n 2, pow_mul,
      show (1 / 8 : ℝ) ^ 2 = 2 * (2 * (1 / 256)) by norm_num, mul_pow, mul_pow]
    ring
  rw [hs]
  refine diff_norm _ _ _ _ _ fun i hi => diff_norm _ _ _ _ _ fun j hj => ?_
  simp only [Pi.sub_apply, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, K]
  exact hb i hi j hj

end StressTensor.IsingIII.OPE.Buffered.Magnetic
