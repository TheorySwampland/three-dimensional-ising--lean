module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Contraction
import UniqueCFT.Conformal.Radial.FactorMotion
import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith

/-! Two transports for the current tested against a central magnetic
insertion. Weak conservation removes an annular change of cutoff, and
a single contraction transfers the far rotation identity. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {J : Odd.Field μ} {χ ψ : RealTest} {u : Space μ} {d s : ℝ} {G : Ambient μ}

/-- The replacement cutoff need only agree with the original near the
center and beyond the middle annulus. -/
theorem moment_of_cutoff (hJ : Odd.Conserved hμ hcf.1 d J) (hu : Mode hcf.1 Δ u)
    (hχ : Odd.Cutoff χ) (hc : HasCompactSupport ⇑ψ)
    (ht : tsupport ⇑(ψ - χ) ⊆ {y | 1/16 < radius y ∧ radius y < 1/2})
    (hs : 0 < s) (hb : s ≤ 1/1024) (hG : G ∈ localSpace μ (outside 1)) (j : Fin 3) :
    Odd.moment hμ hcf.1 d J s ψ (Odd.insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j =
      Odd.moment hμ hcf.1 d J s χ (Odd.insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j := by
  rw [← sub_eq_zero, ← Odd.moment_sub hμ hcf.1 hJ.mode s hc hχ.compact _ _ continuous_const]
  refine Odd.moment_zero hμ hcf hJ hs (hc.sub hχ.compact)
    (Odd.insert_bounded hμ hcf.1 hu 0 s) ?_ ?_ j
  · intro x hx
    refine localSpace_mono μ (separated_ball ?_) (Odd.insert_inside hμ hcf.1 Δ u 0 hs)
    rw [sub_zero]
    linarith only [(ht hx).1, hb]
  intro x hx
  rw [← outsideAt_zero] at hG
  refine localSpace_mono μ (outsideAt_subset ?_) hG
  rw [sub_zero]
  linarith only [(ht hx).2, hb]

/-- Pulling the exterior test back under a half-scale contraction doubles
its distance to the center. The rotation factor is strictly positive. -/
theorem rotation_of_far (hJ : Odd.Conserved hμ hcf.1 d J) (hu : Mode hcf.1 Δ u)
    (hχ : Odd.Cutoff χ) (hs : 0 < s) (hb : s ≤ 1/1024) (hG : G ∈ localSpace μ (outside 1))
    {i j : Fin 3} (hz : ∀ H ∈ localSpace μ (outside 2),
      Odd.rotation hμ hcf.1 d J s χ (Odd.insertAt hμ hcf.1 Δ u 0 s) H i j = 0) :
    Odd.rotation hμ hcf.1 d J s χ (Odd.insertAt hμ hcf.1 Δ u 0 s) G i j = 0 := by
  have hr : (0 : ℝ) < 1/2 := by norm_num
  have hg : G ∈ localSpace μ (outsideAt 0 (2 * (1/2))) := by
    rw [outsideAt_zero, show (2 : ℝ) * (1/2) = 1 by norm_num]
    exact hG
  have he := hz _ (unplace_double hμ hcf.1 hr hg)
  rw [Odd.rotation_contraction hμ hcf hJ hχ hu hs hb hr (by norm_num) hG] at he
  exact (mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos hr _).ne'

end StressTensor.IsingIII.EvenCurrent
