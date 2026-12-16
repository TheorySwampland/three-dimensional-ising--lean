module

public import UniqueCFT.Lattice.Roll.Budget
public import UniqueCFT.Entropy.Roll.Table

/-! Vanishing of remote-root information in a thin annulus on the
original saturated sequence. The width is fixed before the lattice
limit. The overlap of the physical comparison intervals is at most two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Saturation
open Selection MeasureTheory Filter Set Real QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {α A B g c ε : ℝ} {t e : ℕ → ℝ}
    {w : ℕ → ℝ → ℝ} {q : ℝ → ℝ → ℝ}

private theorem finish {F G δ d : ℝ} (hδ : 0 < δ) (h : A < B)
    (h₁ : G ≤ δ^3 * ε/(32*π)) (h₂ : d = δ * ε / (4*(B-A)))
    (h₃ : 2*δ^3 * F ≤ 2*(16*π) * G + 4*δ^2*d*(B-A)) : F ≤ ε := by
  have hd := sub_pos.mpr h
  have hx : 4*δ^2*d*(B-A) = δ^3*ε := by
    rw [h₂]
    field_simp
  have hy := (le_div_iff₀ (by positivity : 0 < 32*π)).mp h₁
  rw [hx] at h₃
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ^3 by positivity)
  linarith only [hy,h₃]

/-- The small-arm and two-guard inputs concern one and the same
variance-normalized field sequence. -/
theorem thin (hm : ∀ j, Mask (angleMask (w j)) (e j)) (he : Tendsto e atTop (𝓝 0))
    (hα : 0 < α)
    (hs : Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) (t j+s)) q)
    (hq : ArmLaw q g) (hg : Small (planeEntropy ν) t)
    (hab : A ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      (∫ u in A..B, signal (planeEntropy ν) y c (t j+u)) ≤ ε := by
  rcases hab.eq_or_lt with rfl | hab
  · exact .of_forall fun _ => .of_forall fun _ => by simpa using hε.le
  obtain ⟨τ,η,δ,hτ,hη,hη',h₁,hδ,hd,hm'⟩ := choose_guard hc
  let d := δ * ε / (4*(B-A))
  have hd' : 0 < d := div_pos (mul_pos hδ hε) (mul_pos (by norm_num) (sub_pos.mpr hab))
  have hi := masked_small hm hα hs hq (show A ≤ B+1 by linarith)
    (show 0 < δ^3 * ε/(32*π) by positivity)
  obtain ⟨v,hv,hv'⟩ := hi.and (show ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Ioc 0 δ from
    Ioc_mem_nhdsGT hδ) |>.exists
  obtain ⟨n,x,hx,hn,hx₁,hx₂,hj⟩ := select hg hab hτ hη hη' h₁ hδ hv'.1 hm' hd'
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hx.1)
  filter_upwards [Ioc_mem_nhdsGT hp] with y hy
  filter_upwards [hv,hj,he.eventually_lt_const (show 0 < δ/4 by positivity)] with j h₄ h₅ h₆
  apply finish hδ hab h₄ (show d = _ from rfl)
  exact table hτ.1 hη hη' h₁ hδ hd hc hv'.1 hv'.2 hx hx₁ hx₂
    (planeStripEntropy ν) (hm j) h₆.le hy.1.le (by linarith [hy.2]) hd'.le hn h₅

theorem physical_log (S : Finset Site → ℝ) (T y c : ℝ) (ha : 0 < A) (hab : A ≤ B) :
    (∫ r in Ioc A B, (exp T)^2*r * remoteLoss S y c (exp T*r)) =
      ∫ u in (log A)..(log B), signal S y c (T+u) := by
  have hd : ∀ u ∈ Ioo (min (log A) (log B)) (max (log A) (log B)),
      HasDerivAt exp (exp u) u := fun _ _ => hasDerivAt_exp _
  have hu := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun r => (exp T)^2*r * remoteLoss S y c (exp T*r)) continuous_exp.continuousOn hd
    (fun u _ => (exp_pos u).le)
  rw [exp_log ha, exp_log (ha.trans_le hab), intervalIntegral.integral_of_le hab] at hu
  rw [← hu]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [signal,Function.comp_apply]
  rw [exp_add]
  ring

theorem thin_physical (hm : ∀ j, Mask (angleMask (w j)) (e j)) (he : Tendsto e atTop (𝓝 0))
    (hα : 0 < α)
    (hs : Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) (t j+s)) q)
    (hq : ArmLaw q g) (hg : Small (planeEntropy ν) t)
    (ha : 0 < A) (hab : A ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, (∫ r in Ioc A B, (exp (t j))^2*r *
      remoteLoss (planeEntropy ν) y c (exp (t j)*r)) ≤ ε := by
  simp_rw [physical_log _ _ _ _ ha hab]
  exact thin hm he hα hs hq hg (log_le_log ha hab) hc hε

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
