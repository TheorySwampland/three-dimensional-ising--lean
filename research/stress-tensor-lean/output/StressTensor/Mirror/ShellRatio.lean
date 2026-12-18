module

public import StressTensor.Mirror.Line
public import StressTensor.Mirror.Shell

/-!
# Projection at the actual lattice shells

In the notation of the fixed-template argument, A and Z may have
different supports. The scalar c is independent of t. The same bound
applies at changing input radii and to non-unit, even zero, readings A.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing

variable {ν : CriticalState} {S U : Finset Site} {A Z : SpinConfiguration → ℝ}
    {r t B α p ε M : ℝ}

def forecast (ν : CriticalState) (hA : SpinLocal S A) (t : ℝ) : Ambient ν :=
  Q ν t (reading ν hA)

theorem forecast_pos (hZ : SpinLocal U Z) (hr : 0 < r) (hz : Inside r U)
    (hB : 1 < B) (ha : 0 < α) (hy : 0 < ‖forecast ν hZ r‖)
    (hret : ∀ s : ℝ, r ≤ s → α * ‖forecast ν hZ s‖ ≤ ‖forecast ν hZ (B*s)‖)
    (ht : r ≤ t) : 0 < ‖forecast ν hZ t‖ := by
  have hp (n : ℕ) : 0 < ‖forecast ν hZ (B^n*r)‖ := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_pos ha ih).trans_le (hret _ (le_mul_of_one_le_left hr.le (one_le_pow₀ hB.le)))
  obtain ⟨n, _, hu⟩ := exists_nat_pow_near ((one_le_div hr).mpr ht) hB
  exact (hp (n+1)).trans_le (Q_antitone ν hZ (hz.mono ht) ((div_lt_iff₀ hr).mp hu).le)

/-- A uniform scalar on the original lattice predicted by the actual
shell. The only analytic inputs are lower retention and one-step fitting. -/
theorem shell_fixed (hA : SpinLocal S A) (hZ : SpinLocal U Z)
    (hr : 0 < r) (hx : Inside r S) (hz : Inside r U)
    (hB : 1 < B) (hp : 0 ≤ p) (hgap : blockRate B p < α)
    (hy : 0 < ‖forecast ν hZ r‖)
    (hret : ∀ s : ℝ, r ≤ s → α * ‖forecast ν hZ s‖ ≤ ‖forecast ν hZ (B*s)‖)
    (hfit : ∀ t : ℝ, r ≤ t → ∀ c : ℝ, ∃ d : ℝ,
      ‖forecast ν hA (B*t) - d • forecast ν hZ (B*t)‖ ≤
        blockRate B p * ‖forecast ν hA t - c • forecast ν hZ t‖) :
    ∃ c : ℝ, |c| ≤ tailFactor α (blockRate B p) * ‖reading ν hA‖ / ‖forecast ν hZ r‖ ∧
      ∀ t : ℝ, r ≤ t → ‖forecast ν hA t - c • forecast ν hZ t‖ ≤
        powerFactor B α p * (r / t) ^ p * ‖reading ν hA‖ := by
  obtain ⟨c, hc, he⟩ := fixed_coefficient (forecast ν hA) (forecast ν hZ) hr hB hp hgap hy hret
    (fun _ _ hrs hst => Q_difference ν hA hZ (hx.mono hrs) (hz.mono hrs) hst) hfit
  have hsmall : ‖forecast ν hA r‖ ≤ ‖reading ν hA‖ := Q_norm_le _ _
  refine ⟨c, (le_div_iff₀ hy).mpr (hc.trans (mul_le_mul_of_nonneg_left hsmall
    (tailFactor_pos (blockRate_pos hB p).le hgap).le)), fun t ht => ?_⟩
  exact (he t ht).trans (mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg (powerFactor_pos hB hgap).le
      (Real.rpow_nonneg (div_nonneg hr.le (hr.le.trans ht)) p)))

/-- Fixed-template estimate with exponent p. In the double-mirror sector
we use p = 3 + δ. The constants are independent of r, A, Z and t. -/
theorem shell_fixed_of_line (hA : SpinLocal S A) (hZ : SpinLocal U Z)
    (hr : 0 < r) (hx : Inside r S) (hz : Inside r U)
    (hB : 1 < B) (hp : 0 ≤ p) (hgap : blockRate B p < α)
    (hy : 0 < ‖forecast ν hZ r‖)
    (hret : ∀ s : ℝ, r ≤ s → α * ‖forecast ν hZ s‖ ≤ ‖forecast ν hZ (B*s)‖)
    (he : 0 ≤ ε) (ha : ε < α) (hrate : fitRate M α ε ≤ blockRate B p)
    (hstep : ∀ t : ℝ, r ≤ t → LineStep (forecast ν hA) (forecast ν hZ) t B M ε) :
    ∃ c : ℝ, |c| ≤ tailFactor α (blockRate B p) * ‖reading ν hA‖ / ‖forecast ν hZ r‖ ∧
      ∀ t : ℝ, r ≤ t → ‖forecast ν hA t - c • forecast ν hZ t‖ ≤
        powerFactor B α p * (r / t) ^ p * ‖reading ν hA‖ :=
  shell_fixed hA hZ hr hx hz hB hp hgap hy hret fun _ ht =>
    (hstep _ ht).fit (forecast_pos hZ hr hz hB ((blockRate_pos hB p).trans hgap) hy hret ht)
      he ha (hret _ ht) hrate

end StressTensor.Mirror
end
