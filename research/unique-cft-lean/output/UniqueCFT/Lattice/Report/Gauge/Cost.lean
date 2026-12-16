module

public import UniqueCFT.Lattice.Report.Gauge.Contrast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Passing from a local covariance estimate to a Lipschitz comparison
of normalized posterior tests. The baseline evidence and the rare
common report probabilities cancel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing
open scoped Classical

variable {ν : CriticalState} {X F Q A B : Reading} {S T U : Finset Site}
    {m C δ a b u v p q : ℝ}

private theorem scalar_change (hm : 0 < m) (hc : 0 ≤ C)
    (ha : m ≤ a) (hb : m ≤ b) (hb' : b ≤ 1)
    (hq : |a-b| ≤ C) (hu : |p-q| ≤ C * δ) (hv : |q| ≤ δ)
    (he : a*b*(u-v) = b*(p-q)-q*(a-b)) : |u-v| ≤ 2 * (C*δ) / m^2 := by
  have hb₀ := hm.trans_le hb
  rw [le_div_iff₀ (by positivity),mul_comm _ (m^2),pow_two]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul ha hb hm.le (hm.le.trans ha))
    (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (mul_pos (hm.trans_le ha) hb₀),← abs_mul,he,two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos hb₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb').trans hu
  · rw [abs_mul,mul_comm]
    exact mul_le_mul hq hv (abs_nonneg _) hc

theorem Contrast.change (h : Contrast ν X F T δ) (hx : Positive S X)
    (ha : Positive T A) (hb : Positive T B) (hm : 0 < m)
    (hla : ∀ σ, m ≤ A σ) (hlb : ∀ σ, m ≤ B σ) (hub : ∀ σ, B σ ≤ 1)
    (hq : SpinLocal T Q) (hc : 0 ≤ C) (hQ : ∀ σ, |Q σ| ≤ C)
    (h₁ : weightedMean ν X A - weightedMean ν X B = weightedMean ν X Q)
    (h₂ : weightedMean ν X (fun σ => F σ * A σ) - weightedMean ν X (fun σ => F σ * B σ) =
      weightedMean ν X (fun σ => F σ * Q σ)) :
    |weightedMean ν (fun σ => X σ * A σ) F - weightedMean ν (fun σ => X σ * B σ) F| ≤
      2 * (C*δ) / m^2 := by
  have hu : |weightedMean ν X A - weightedMean ν X B| ≤ C := by
    rw [h₁]
    exact hx.abs_mean ν hq hQ
  have hv : |cov ν X F B| ≤ δ := h B hb.support (fun σ => by
    rw [abs_of_pos (hb.pos σ)]
    exact hub σ)
  have he : cov ν X F A - cov ν X F B = cov ν X F Q := by
    unfold cov
    rw [← h₁, ← h₂]
    ring
  refine scalar_change hm hc (hx.le_mean ν ha.support hla) (hx.le_mean ν hb.support hlb)
    (hx.mean_le ν hb.support hub) hu ((congrArg abs he).trans_le (h.scale hq hc hQ)) hv ?_
  rw [cov_swap ν X F A,cov_swap ν X F B,cov_factor ν hx ha,cov_factor ν hx hb]
  ring

theorem pairing_mean (ν : CriticalState) (hx : SpinLocal S X) (ha : SpinLocal T A)
    (hb : SpinLocal T B) (hf : SpinLocal U F)
    (he : (∫ σ, (A σ-B σ)*(X σ*F σ) ∂ν.val.toMeasure) =
      ∫ σ, Q σ*(X σ*F σ) ∂ν.val.toMeasure) :
    weightedMean ν X (fun σ => F σ * A σ) - weightedMean ν X (fun σ => F σ * B σ) =
      weightedMean ν X (fun σ => F σ * Q σ) := by
  rw [← mean_sub ν hx (hf.product ha) (hf.product hb), weightedMean,weightedMean]
  apply congrArg (· / _)
  refine Eq.trans ?_ (he.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only; ring)
  · exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only; ring)

end UniqueCFT.Report.Gauge
end
