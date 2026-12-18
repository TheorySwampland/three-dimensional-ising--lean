module

public import StressTensor.Affine.Exchange.Volume
public import StressTensor.Affine.Comparison

/-! Using only the small-volume translation estimate. Above the threshold
the first moments of the two full observations suffice separately. No
translation estimate is taken through a limit in the volume. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size size_nonneg)

variable {ν : CriticalState} {A : Tensor} {ρ : RealTest} {G : Reading}
    {r c R M L B η κ δ : ℝ} {s t : ℕ}

theorem reduced (h : Widths R s t) (hκ : 4*δ ≤ κ) (hu : R/t ≤ (s:ℝ)^δ) (η : ℝ) :
    transient R s t η κ ≤ ((t:ℝ)/R)^η + (R/t)^4*(s:ℝ)^(-δ) := by
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast h.odd.pos
  have hp := zero_lt_one.trans_le hs
  have hr := h.pos
  have he : (R/t)^3*(s:ℝ)^(-κ) ≤ (s:ℝ)^(-δ) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 3)
      (by positivity : 0 ≤ (s:ℝ)^(-κ))).trans ?_
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  rw [transient, show (7:ℕ) = 4+3 by rfl, pow_add, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity)) _

theorem large_volume (h : Admissible r c R s t M L) (hB : 0 ≤ B)
    (hs : |full ν ρ A R s G| ≤ B * (R/s)^3 * size ν G)
    (ht : |full ν ρ A R t G| ≤ B * (R/t)^3 * size ν G)
    (hu : (s:ℝ)^δ ≤ R/t) (η : ℝ) :
    |full ν ρ A R t G - full ν ρ A R s G| ≤
      28*B * (((t:ℝ)/R)^η + (R/t)^4*(s:ℝ)^(-δ)) * size ν G := by
  have hg := size_nonneg ν G
  have hr := zero_lt_one.trans_le h.radius
  have hp : 0 < (s:ℝ) := by exact_mod_cast h.odd.pos
  have hv := (abs_sub _ _).trans (add_le_add ht (hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.volume hB) hg)))
  have hw : (R/t)^3 ≤ (R/t)^4*(s:ℝ)^(-δ) := by
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_succ (R/t) 3]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  refine hv.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw.trans (le_add_of_nonneg_left
      (by positivity : 0 ≤ ((t:ℝ)/R)^η))) (by positivity : 0 ≤ 28*B)) hg))
  ring

theorem inner_smooth (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1/8) :
    ∃ C : ℝ, WindowBound ρ C := by
  refine window_bound ?_ ρ.smooth'
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/8))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hi x (subset_tsupport _ hx)).le

end StressTensor.Affine.Exchange
end
