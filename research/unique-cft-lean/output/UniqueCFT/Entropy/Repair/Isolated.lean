module

public import UniqueCFT.Entropy.Repair.Pair
public import UniqueCFT.Entropy.Loop.ForceStraight
public import UniqueCFT.Entropy.Inner.Parameter

/-! The two remaining one-radius errors have no dependence on the
neighbouring radius. The isolated term retains the difference inside
the integral. Only the subtracted tail of the straight arm occurs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open MeasureTheory Set Filter Real Geometry

variable {S : Finset Site → ℝ} {M N s r β D : ℝ}

def soloError (S : Finset Site → ℝ) (r β : ℝ) :=
  ∫ θ in Ioc 0 (β/2), sin θ * (r^2 * isolated S r β θ) - Inner.fullCharge S r θ

def sweepError (S : Finset Site → ℝ) (r β : ℝ) :=
  (∫ θ in Ioo (β/2) (π/2), Inner.fullProfile S r θ) - pairLog S (log r)

theorem soloError_nonneg (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hr : 0 < r) (hb : 0 < β) (hp : β < π) :
    0 ≤ soloError S r β := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  rw [Pi.zero_apply, sub_nonneg, mul_left_comm, ← mul_assoc]
  exact isolated_fullCharge h hf he hr hb hp ⟨hθ.1,hθ.2.trans (half_le_self hb.le)⟩

theorem reference_wedge (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hn : 0 < N) (hs : 0 < s) (u : ℝ) (hb : 0 < β) (hp : β < π) (hd : 0 ≤ D) :
    (reference h hf hn hs u hb hp hd).wedge = D / s * soloError S (N*s) β := by
  change D / s * ((N*s)^2 * ∫ θ in (0:ℝ)..(β/2),
    sin θ * (isolated S (N*s) β θ - straight S (N*s) θ)) = _
  rw [intervalIntegral.integral_of_le (half_pos hb).le, ← integral_const_mul, soloError]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  have ht : θ ∈ Ioo 0 (π/2) := ⟨hθ.1,hθ.2.trans_lt (by linarith only [hp])⟩
  have he := straight_eq S (mul_pos hn hs) ht
  unfold Inner.fullProfile at he
  linarith only [he]

theorem reference_sweep (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hn : 0 < N) (hs : 0 < s) (u : ℝ) (hb : 0 < β) (hp : β < π) (hd : 0 ≤ D) :
    (reference h hf hn hs u hb hp hd).sweep = D / (2*s) * sweepError S (N*s) β := by
  change D / (2*s) * ((∫ θ in (β/2)..(π/2),
    2 * (N*s)^2 * (sin θ * straight S (N*s) θ)) - N*s*stripGap S (2*(N*s))) = _
  rw [sweepError, pairLog, exp_log (mul_pos hn hs),
    intervalIntegral.integral_of_le (by linarith only [hp] : β/2 ≤ π/2),
    integral_Ioc_eq_integral_Ioo]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hθ =>
    straight_eq S (mul_pos hn hs) ⟨(half_pos hb).trans hθ.1,hθ.2⟩

end UniqueCFT.Entropy.Sweep.Shoulder
end
