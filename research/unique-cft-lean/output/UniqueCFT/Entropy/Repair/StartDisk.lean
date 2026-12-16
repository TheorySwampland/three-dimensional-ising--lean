module

public import UniqueCFT.Entropy.Repair.Start
public import UniqueCFT.Geometry.ArcEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exterior rolling disk on the retained side of the same-sign
start, expressed in the physical local coordinates of the cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Real Set Metric Sweep.Anchor

variable {G : CapGraph} {N R r a θ ρ : ℝ}

theorem start_avoid (hn : 0 < N) (hp : Patch G (N*R) (N*r) a)
    (hθ : θ ∈ Icc 0 (a/100)) (hρ : 0 < ρ) (hs : 2*ρ ≤ R) (hs' : 2*ρ ≤ r) :
    Disjoint (ball (pole (N*(R+2*r)) + (N*((R+2*r)+ρ)) • asComplex (normal θ)) (N*ρ))
      (startSide G.body N R r a) := by
  have hr := (mul_pos_iff_of_pos_left hn).mp hp.inner
  have ha : |-θ| ≤ 1/2 := by
    rw [abs_neg,abs_of_nonneg hθ.1]
    linarith only [hθ.2,hp.tiny.small]
  have hx : (normal (-θ)).1 ≤ 0 := by
    change sin (-θ) ≤ 0
    rw [sin_neg,neg_nonpos]
    exact sin_nonneg_of_nonneg_of_le_pi hθ.1
      (by linarith only [hθ.2,hp.tiny.small,two_le_pi])
  have he := hp.start_exterior (Up.of_angle ha) hx (mul_pos hn hρ)
    (by linarith only [mul_le_mul_of_nonneg_left hs hn.le])
    (by linarith only [mul_le_mul_of_nonneg_left hs' hn.le])
  let c := pole (N*(R+2*r)) + (N*((R+2*r)+ρ)) • asComplex (normal θ)
  have hc : frame N (p₀ R r a) (angle (n₀ a)) r 1 c =
      asComplex ((G.T+N*ρ) • normal (-θ)) := by
    rw [start_frame hr,hp.radius]
    apply Complex.ext <;>
      simp only [c,pole,asComplex,normal,Complex.add_re,Complex.add_im,Complex.smul_re,
        Complex.smul_im,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,sin_neg,cos_neg] <;> ring
  refine disjoint_left.mpr fun z hz hu => ?_
  have hw : frame N (p₀ R r a) (angle (n₀ a)) r 1 z ∈
      ball (asComplex ((G.T+N*ρ) • normal (-θ))) (N*ρ) := by
    rw [← hc,mem_ball,frame_dist hr.ne' (Or.inr rfl)]
    exact hz
  rw [startSide,localSide,mem_preimage,side,ite_eq_left hr] at hu
  exact he hw hu

end UniqueCFT.Entropy.Repair
end
