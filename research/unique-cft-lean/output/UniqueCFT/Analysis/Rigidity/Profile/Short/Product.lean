module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combining a linear readout and a vector-valued coefficient at
a moving configuration adds their polynomial losses. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Filter
open scoped Topology ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℕ} {A B r : ℝ}
    {f : ℝ → W →L[ℝ] V} {g : ℝ → W}

theorem apply_bound (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ r)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hu : ∀ k ≤ p, ‖iteratedDeriv k f 0‖ ≤ A*r^k)
    (hv : ∀ k ≤ p, ‖iteratedDeriv k g 0‖ ≤ B*r^k) :
    ‖iteratedDeriv p (fun t => f t (g t)) 0‖ ≤ 2^p*A*B*r^p := by
  induction p generalizing A B f g with
  | zero =>
    have hu' := hu 0 le_rfl
    have hv' := hv 0 le_rfl
    simp only [iteratedDeriv_zero,pow_zero,mul_one,one_mul] at hu' hv' ⊢
    exact ((f 0).le_opNorm _).trans (mul_le_mul hu' hv' (norm_nonneg _) ha)
  | succ p ih =>
    have hc : deriv (fun t => f t (g t)) =ᶠ[𝓝 (0:ℝ)]
        fun t => deriv f t (g t) + f t (deriv g t) := by
      have hf₁ : ContDiffAt ℝ 1 f 0 := hf.of_le (by simp)
      have hg₁ : ContDiffAt ℝ 1 g 0 := hg.of_le (by simp)
      filter_upwards [hf₁.eventually (by simp),hg₁.eventually (by simp)] with t ht hu
      exact deriv_clm_apply (ht.differentiableAt one_ne_zero) (hu.differentiableAt one_ne_zero)
    have hf' : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (by simp)
    have hg' : ContDiffAt ℝ ∞ (deriv g) 0 := hg.derivWithin (by simp)
    have h₁ (k : ℕ) (hk : k ≤ p) : ‖iteratedDeriv k (deriv f) 0‖ ≤ (A*r)*r^k := by
      rw [←iteratedDeriv_succ',mul_assoc,←pow_succ']
      exact hu _ (Nat.succ_le_succ hk)
    have h₂ (k : ℕ) (hk : k ≤ p) : ‖iteratedDeriv k (deriv g) 0‖ ≤ (B*r)*r^k := by
      rw [←iteratedDeriv_succ',mul_assoc,←pow_succ']
      exact hv _ (Nat.succ_le_succ hk)
    rw [iteratedDeriv_succ',hc.iteratedDeriv_eq p,iteratedDeriv_fun_add
      ((hf'.clm_apply hg).of_le (by simp)) ((hf.clm_apply hg').of_le (by simp))]
    exact (norm_add_le _ _).trans ((add_le_add
      (ih (mul_nonneg ha hr) hb hf' hg h₁ (fun k hk => hv k (Nat.le_succ_of_le hk)))
      (ih ha (mul_nonneg hb hr) hf hg' (fun k hk => hu k (Nat.le_succ_of_le hk)) h₂)
      ).trans_eq (by ring))

end UniqueCFT.Rigidity.Profile.Short
end
