module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplaceWord
public import UniqueCFT.Conformal.Diamond.Geometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Splitting the time coordinate from the spatial coordinates inside
one Fourier kernel. The time factor need not be bounded away from
the compact support of the inserted test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

theorem phase_slices (g : RealTest) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (y : Fin 2 → ℝ) (φ : ℝ → ℂ) (hφ : Continuous φ) :
    (∫ x : Point 2, φ (x 0) * Complex.exp (Complex.I *
      ∑ i : Fin 2, (x i.succ : ℂ) * (y i : ℂ)) * (g x : ℂ)) =
    ∫ t : ℝ, φ t * spatial g t y := by
  let F (x : Point 2) := φ (x 0) * Complex.exp (Complex.I *
    ∑ i : Fin 2, (x i.succ : ℂ) * (y i : ℂ)) * (g x : ℂ)
  have hF : Continuous F := by unfold F; fun_prop
  have hs : HasCompactSupport F := by
    rw [hasCompactSupport_iff_eventuallyEq] at hg ⊢
    exact hg.mono fun x hx => by simp [F, hx]
  have hi := hF.integrable_of_hasCompactSupport (μ := volume) hs
  have hm := (volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0).symm
  have hp := hm.integrable_comp_of_integrable hi
  refine (hm.integral_comp' F).symm.trans ((integral_prod _ hp).trans ?_)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [spatial, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (t,z) =
      (Fin.cons t z : Point 2) := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.zero_succAbove]
  simp only [Function.comp_apply, he, F, Fin.cons_succ, Fin.cons_zero, mul_assoc]

theorem pointLaplace_slices (g : RealTest) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (ξ : Point 2) :
    pointLaplace g ξ = ∫ t : ℝ, damping t (ξ 0) * spatial g t (Fin.tail ξ) :=
  phase_slices g hg (Fin.tail ξ) (fun t => damping t (ξ 0)) (by unfold damping; fun_prop)

private theorem set_time (s t : ℝ) (z : Fin 2 → ℝ) :
    (Fin.cons t z : Point 2) + (s - t) • Diamond.time = Fin.cons s z := by
  apply funext
  intro i
  cases i using Fin.cases with
  | zero => simp [Diamond.time]
  | succ i =>
    have ht : Diamond.time i.succ = 0 := by fin_cases i <;> rfl
    simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_succ, ht, smul_zero, add_zero]

theorem spatial_at_time {f g : RealTest} {s : ℝ} {ρ : ℝ → ℝ}
    (he : ∀ x, g x = ρ (x 0) * f (x + (s - x 0) • Diamond.time))
    (t : ℝ) (y : Fin 2 → ℝ) : spatial g t y = (ρ t : ℂ) * spatial f s y := by
  rw [spatial, spatial, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [he, Fin.cons_zero, set_time, Complex.ofReal_mul, mul_left_comm]

end UniqueCFT.GNS.Spectrum.Wick
end
