module

public import UniqueCFT.Entropy.Roll.LinearCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform length threshold for the actual normalized open-wing
reading. The threshold is chosen before either radius or the lattice
scale and is independent of the angular phase. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Metric Real MeasureTheory Geometry.Roll

variable {S : Finset Site → ℝ} {κ x M β η R r : ℝ}

theorem ratio_contact (hR : R ∈ Icc (7/8:ℝ) (9/8))
    (hr : r ∈ Icc (7/8:ℝ) (9/8)) : (R+r)/r ∈ Icc (3/2) 3 := by
  have hp : 0 < r := by linarith only [hr.1]
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hR.1,hR.2,hr.1,hr.2]

theorem linearCurve (hs : StripEntropy S M) (hk : κ ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 π)
    (ha : 0 < η) (he : κ+η < sin (β/2)) (hx : x ∈ Ioc 0 (κ/2048)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N > 0, ∀ R ∈ Icc (7/8:ℝ) (9/8), ∀ r ∈ Icc (7/8:ℝ) (9/8),
      ∀ ψ ∈ Icc (3*π/8) (π/2), ∀ ℓ ∈ Icc (0:ℝ) δ, ∀ y : ℝ, 4*ℓ ≤ y*r →
      (1-κ/sin (β/2))*(∫ s in (0:ℝ)..ℓ, interior S N (R+κ*s) (r-κ*s) ψ β) ≤
        Curve.reading S (N*r) (ball 0 1) (linear κ (ℓ/r)) (g x '' rear ((R+r)/r) ψ) +
        π*(∫ s in (0:ℝ)..ℓ, N^2*(r-κ*s)*Guard.remoteLoss S y η (N*(r-κ*s))) := by
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hk.2]
  obtain ⟨d,hd,hc⟩ := uniform_cover (show x ∈ Ioo 0 (1/8) from
    ⟨hx.1,by linarith only [hx.2,hk.2]⟩)
  refine ⟨min (1/4) (d/4),by positivity,?_⟩
  intro N hn R hR r hr ψ hp ℓ hl y hy
  have hr' : 0 < r := by linarith only [hr.1]
  have ht := ratio_contact hR hr
  have hh : Geometry.Roll.Linear.Run r κ ℓ :=
    ⟨hr',hk,hl.1,by linarith only [hl.2.trans (min_le_left _ _),hr.1]⟩
  have hg : r ≤ 2*R := by linarith only [hr.2,hR.1]
  have hp' : ψ ∈ Icc (0:ℝ) (π/2) := ⟨by linarith only [hp.1,pi_pos],hp.2⟩
  have hw := (extended_window ht hx' ψ).magnify (mul_pos hn hr')
  rw [← normalized_payment hs hn hr' ht hx' hk.1.le]
  apply linearPhysical hs hn hh hg hp' hβ ha he hy hw (normalized_separation hn hr' ht hp hk hx ℓ)
  intro s hs' z hz
  refine normalized_history hn hr' hc ht hp hk hs'.1 ?_ hz
  rw [← mul_div_assoc,div_le_iff₀ hr']
  linarith only [hs'.2,hl.2.trans (min_le_right _ _),mul_le_mul_of_nonneg_left hr.1 hd.le,hd]

end UniqueCFT.Entropy.Sweep.Roll
end
