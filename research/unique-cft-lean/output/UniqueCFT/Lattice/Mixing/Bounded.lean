module

public import UniqueCFT.Lattice.Mixing.Even
public import UniqueCFT.Lattice.Mixing.Shell
import Mathlib.Tactic.Ring

/-! Uniformly bounded tests and the passage to projected first moments. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent

variable {V : Type*} [Fintype V]

lemma average_mul_scalar (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (F : (V → Bool) → ℝ) :
    DSS.average J h (fun σ => c * F σ) = c * DSS.average J h F := by
  unfold DSS.average
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma average_bounded (J : V → V → ℝ) (h : V → ℝ) {F : (V → Bool) → ℝ}
    {c : ℝ} (hF : ∀ σ, |F σ| ≤ c) :
    |DSS.average J h F| ≤ c := by
  refine (abs_average_le J h F).trans ?_
  rw [← DSS.average_const J h c]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (hF σ) (DSS.mass_pos _ _ _).le) (DSS.part_pos _ _).le

private lemma scale_test {x c : ℝ} (h : |x| ≤ c) :
    |x / c| ≤ 1 ∧ c * (x / c) = x := by
  rcases ((abs_nonneg _).trans h).eq_or_lt with hc | hc
  · have hx := abs_nonpos_iff.mp (h.trans hc.ge)
    simp [hx]
  · rw [abs_div, abs_of_pos hc, div_le_one hc]
    exact ⟨h, mul_div_cancel₀ _ hc.ne'⟩

/-- Covariance homogeneity without a nonvanishing assumption on either bound. -/
lemma scale_covariance (J : V → V → ℝ) (h : V → ℝ) (F H : (V → Bool) → ℝ)
    {a b c : ℝ} (hf : ∀ σ, |F σ| ≤ a) (hh : ∀ σ, |H σ| ≤ b)
    (he : |DSS.average J h (fun σ => F σ / a * (H σ / b)) -
      DSS.average J h (fun σ => F σ / a) * DSS.average J h (fun σ => H σ / b)| ≤ c) :
    |DSS.average J h (fun σ => F σ * H σ) - DSS.average J h F * DSS.average J h H| ≤
      c * a * b := by
  have ha := (abs_nonneg _).trans (hf (fun _ => false))
  have hb := (abs_nonneg _).trans (hh (fun _ => false))
  have heq : (fun σ => F σ * H σ) =
      (fun σ => (a * b) * (F σ / a * (H σ / b))) := by
    funext σ
    rw [mul_mul_mul_comm a b, (scale_test (hf σ)).2, (scale_test (hh σ)).2]
  have hfa : DSS.average J h F = a * DSS.average J h (fun σ => F σ / a) := by
    rw [← average_mul_scalar]
    exact congrArg (DSS.average J h) (funext fun σ => (scale_test (hf σ)).2.symm)
  have hhb : DSS.average J h H = b * DSS.average J h (fun σ => H σ / b) := by
    rw [← average_mul_scalar]
    exact congrArg (DSS.average J h) (funext fun σ => (scale_test (hh σ)).2.symm)
  rw [heq, average_mul_scalar, hfa, hhb, mul_mul_mul_comm a _ b, ← mul_sub,
    abs_mul, abs_of_nonneg (mul_nonneg ha hb), mul_assoc c, mul_comm c]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg ha hb)

section FiniteGraph

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

/-- Even-channel covariance on an arbitrary finite graph, with general
uniform bounds on the two local observables. -/
theorem covariance_even_bounded (g : Graph X E) {U W : Finset X}
    {F H : (X → Bool) → ℝ} {a b : ℝ} (hf : ∀ σ, |F σ| ≤ a) (hh : ∀ σ, |H σ| ≤ b)
    (lf : SpinLocal U F) (lh : SpinLocal W H) (he : ∀ σ, F (fun v => !σ v) = F σ) :
    |DSS.average (IsingI.Harnack.coupling g) 0 (fun σ => F σ * H σ) -
      DSS.average (IsingI.Harnack.coupling g) 0 F *
        DSS.average (IsingI.Harnack.coupling g) 0 H| ≤
      8 * (Wiring.wiredCorrelation (IsingI.Harnack.coupling g) U W) ^ 2 * a * b := by
  apply scale_covariance _ _ _ _ hf hh
  rw [← Wiring.couplingOn_univ]
  exact covariance_even_wired g Finset.univ (Finset.subset_univ (U ∪ W))
    (fun σ => (scale_test (hf σ)).1) (fun σ => (scale_test (hh σ)).1)
    (fun σ τ h => congrArg (· / a) (lf σ τ h))
    (fun σ τ h => congrArg (· / b) (lh σ τ h))
    (fun σ => by rw [he])

end FiniteGraph

end UniqueCFT.Mixing

end
