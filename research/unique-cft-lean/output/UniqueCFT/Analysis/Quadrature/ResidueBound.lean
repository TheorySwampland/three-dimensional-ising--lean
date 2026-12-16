module

public import UniqueCFT.Analysis.Quadrature.ResidueShell
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First derivative and quadrature errors on a moving shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature.Residue

open Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ χ : Point → ℝ} {g : Point → E} {A B C r R : ℝ}

theorem Shell.piece_bound (h : Shell ρ χ A B) (d : Decay ρ g C)
    (hr : 2 ≤ r) (hR : r ≤ R) (x v : Point) (hx : r ≤ ρ x) (hv : ‖v‖ = 1) :
    ∃ w : E, HasDerivAt (fun t : ℝ => piece χ g R (x+t • v)) w 0 ∧
      ‖w‖ ≤ 2*B*C*r^(-7/2:ℝ) := by
  have hr' : 0 < r := by linarith only [hr]
  have hR' := hr'.trans_le hR
  have hx' : 1 ≤ ρ x := by linarith only [hr,hx]
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hl' : HasDerivAt (fun t : ℝ => R⁻¹ • (x+t • v)) (R⁻¹ • v) 0 := hl.const_smul (R⁻¹)
  have hg : HasDerivAt (fun t : ℝ => g (x+t • v)) (fderiv ℝ g x v) 0 := by
    have hh : DifferentiableAt ℝ g (x+(0:ℝ) • v) := by
      rw [zero_smul,add_zero]
      exact (d.smooth x hx').differentiableAt one_ne_zero
    simpa only [zero_smul,add_zero,Function.comp_def] using! hh.hasFDerivAt.comp_hasDerivAt 0 hl
  have hc : HasDerivAt (fun t : ℝ => χ (R⁻¹ • (x+t • v)))
      (fderiv ℝ χ (R⁻¹ • x) (R⁻¹ • v)) 0 := by
    simpa only [zero_smul,add_zero,Function.comp_def] using!
      (h.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hl'
  have hex : HasDerivAt (fun t : ℝ => piece χ g R (x+t • v))
      (χ (R⁻¹ • x) • fderiv ℝ g x v + fderiv ℝ χ (R⁻¹ • x) (R⁻¹ • v) • g x) 0 := by
    simpa only [zero_smul,add_zero] using! hc.smul hg
  refine ⟨_,hex,(norm_add_le _ _).trans ?_⟩
  have hB := h.nonneg
  have hC := d.nonneg
  have hg' : ‖g x‖ ≤ C*r^(-5/2:ℝ) :=
    (d.value x hx').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr' hx (by norm_num)) hC)
  have hd : ‖fderiv ℝ g x v‖ ≤ C*r^(-7/2:ℝ) := by
    refine ((fderiv ℝ g x).le_opNorm v).trans ?_
    rw [hv,mul_one]
    exact (d.gradient x hx').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr' hx (by norm_num)) hC)
  have hc' : ‖fderiv ℝ χ (R⁻¹ • x) (R⁻¹ • v)‖ ≤ B*r⁻¹ := by
    refine ((fderiv ℝ χ _).le_opNorm _).trans ?_
    rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (h.gradient _) (inv_anti₀ hr' hR)
      (by positivity) hB
  have he : r⁻¹*r^(-5/2:ℝ) = r^(-7/2:ℝ) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hr']
    norm_num
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul (h.value _) hd (norm_nonneg _) hB)
    (mul_le_mul hc' hg' (norm_nonneg _) (by positivity))).trans_eq ?_
  linear_combination B*C*he

theorem Shell.jump_bound (h : Shell ρ χ A B) (d : Decay ρ g C)
    (hr : 2 ≤ r) (hR : r ≤ R) (x : Point) (i : Fin 3) :
    ‖iteratedDeriv 1 (fun t : ℝ => jump χ g r R (x+t • Pi.single i (1:ℝ))) 0‖ ≤
      4*B*C*r^(-7/2:ℝ) := by
  rw [iteratedDeriv_one]
  let v : Point := Pi.single i 1
  have hr' : 0 < r := by linarith only [hr]
  rcases lt_or_ge (ρ x) r with hx | hx
  · have ht : Tendsto (fun t : ℝ => x+t • Pi.single i (1:ℝ)) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul,add_zero] using
        (show Continuous (fun t : ℝ => x+t • Pi.single i (1:ℝ)) by fun_prop).tendsto 0
    have he : (fun t : ℝ => jump χ g r R (x+t • Pi.single i (1:ℝ))) =ᶠ[𝓝 0] fun _ => 0 :=
      (h.local_zero hr' hR hx).comp_tendsto ht
    rw [he.deriv_eq,deriv_const,norm_zero]
    have hB := h.nonneg
    have hC := d.nonneg
    positivity
  · have hv : ‖v‖ = 1 := by rw [show v = (Pi.single i 1 : Point) from rfl,Pi.norm_single,norm_one]
    obtain ⟨w,hw,hw'⟩ := h.piece_bound d hr hR x v hx hv
    obtain ⟨z,hz,hz'⟩ := h.piece_bound d hr le_rfl x v hx hv
    have ht : HasDerivAt (fun t : ℝ => jump χ g r R (x+t • Pi.single i (1:ℝ))) (w-z) 0 :=
      hw.sub hz
    rw [ht.deriv]
    exact (norm_sub_le _ _).trans ((add_le_add hw' hz').trans_eq (by ring))

theorem Shell.jump_far [CompleteSpace E] (h : Shell ρ χ A B) (d : Decay ρ g C)
    (hr : 2 ≤ r) (hR : r ≤ R) (hs : R ≤ 2*r) :
    ‖(∑' z : Index, jump χ g r R (castIndex z)) - ∫ x, jump χ g r R x‖ ≤
      (2187*(2*A)^3*(4*B*C))*r^(-1/2:ℝ) := by
  have hr' : 0 < r := by linarith only [hr]
  have hA := h.radius
  have ha : 0 ≤ A := zero_le_one.trans hA
  have ht : 1 ≤ 2*r*A :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hr]) hA
  have hz (x : Point) (hx : 2*r*A < ‖x‖) : jump χ g r R x = 0 := by
    have hu := (mul_le_mul_of_nonneg_right hs ha).trans_lt hx
    rw [jump,h.outer (hr'.trans_le hR) _ hu,
      h.outer hr' _ ((mul_le_mul_of_nonneg_right hR ha).trans_lt hu),sub_self]
  have hc := h.smooth_jump d hr hR
  have he := far (H := 1) (p := 1) (by decide) le_rfl ht hc.continuous hz
    (fun x i => hc.comp (show ContDiff ℝ 1
      (fun t : ℝ => x+t • Pi.single i (1:ℝ)) by fun_prop)) (h.jump_bound d hr hR)
  simp only [Nat.cast_one,one_pow,inv_one,one_smul,div_one,mul_one] at he
  refine he.trans_eq ?_
  have hp : r^3*r^(-7/2:ℝ) = r^(-1/2:ℝ) := by
    rw [← Real.rpow_ofNat,← Real.rpow_add hr']
    norm_num
  rw [← hp]
  ring

end UniqueCFT.Rigidity.Quadrature.Residue
end
