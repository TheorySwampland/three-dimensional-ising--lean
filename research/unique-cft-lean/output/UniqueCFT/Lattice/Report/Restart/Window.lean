module

public import UniqueCFT.Lattice.Report.Restart.Variance
public import UniqueCFT.Lattice.Report.Restart.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform control of the response to a relative calibration change.
Only the fixed physical test used by the shared mark has to be bounded
in second moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {r ε : ℝ} {f : RealTest}

theorem window_bound (W : Allowed P s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    (∫ σ, power W n f σ ∂ν.val.toMeasure) ≤
      2*(squareError ν p s n W.copies P.menu.mark f (W.referenceGain n) +
        ∫ σ, (target ν p (s*n) f σ)^2 ∂ν.val.toMeasure) := by
  let g := W.referenceGain n
  let u := U n f P.menu.mark
  let v := target ν p (s*n) f
  let q := (entries W.copies n).kernel
  let e := fun σ => (q σ).mean (fun x => (g * u x - v σ)^2)
  have hi : Integrable e ν.val.toMeasure :=
    (error_local ν p W.pos hn hr hf W.copies P.menu.mark g (fun z => z^2)).integrable ν.val
  have hj : Integrable (fun σ => (v σ)^2) ν.val.toMeasure :=
    (target_local ν p W.pos hn hr hf).square.integrable ν.val
  have hh (σ : SpinConfiguration) : power W n f σ ≤ 2*(e σ + (v σ)^2) := by
    have hu := (q σ).mean_mono (show ∀ x, (g*u x)^2 ≤ 2*((g*u x-v σ)^2+(v σ)^2) from
      fun x => by linarith only [sq_nonneg (g*u x - 2*v σ)])
    rw [Law.mean_const_mul,Law.mean_add,Law.mean_const] at hu
    exact hu
  apply (integral_mono ((power_local W n f).integrable _) ((hi.add hj).const_mul 2) hh).trans_eq
  rw [integral_const_mul,integral_add' hi hj]
  rfl

theorem eventually_window (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ {s} (W : Allowed P s),
      (∫ σ, power W n f σ ∂ν.val.toMeasure) ≤ B := by
  obtain ⟨θ,hθ,h⟩ := P.window_square
  obtain ⟨C,hc,hC⟩ := h r hr f hf
  obtain ⟨D,hD,hu⟩ := unit_bound ν p
  obtain ⟨A,hA,hW⟩ := exists_window_bound ν
  refine ⟨2*(C+D*(A*(supBound f)^2)),by positivity,?_⟩
  filter_upwards [hC,hu,eventual_margin hr,eventually_gt_atTop 0] with n he hl hm hn
  intro s W
  obtain ⟨hp,hq⟩ := hl s W.pos
  have hθ' := Real.rpow_le_one_of_one_le_of_nonpos
    (Nat.one_le_cast.mpr hn : 1 ≤ (n:ℝ)) (neg_nonpos.mpr hθ.le)
  exact (window_bound W hn hm hf).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((he s W).2.trans (mul_le_of_le_one_right hc.le hθ'))
      (target_second hW hA hp hq W.pos hn hm hf)) zero_le_two)

theorem transformed_change (W : Allowed P s) (n : ℕ) (f : RealTest) (α β : ℝ) :
    (∫ σ, (transformed W n f α σ - transformed W n f β σ)^2 ∂ν.val.toMeasure) ≤
      (α-β)^2 * ∫ σ, power W n f σ ∂ν.val.toMeasure := by
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((power_local W n f).integrable _).const_mul _) (.of_forall ?_)
  intro σ
  rw [transformed_eq,transformed_eq,← Law.mean_sub,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (Law.abs_mean_le _ _) 2).trans
  apply (mean_abs_sq _ _).trans
  change _ ≤ (α-β)^2 * power W n f σ
  rw [power,← Law.mean_const_mul]
  apply Law.mean_mono
  intro x
  rw [← mul_pow,sq_le_sq]
  exact (profile_change _ _).trans_eq (congrArg abs (by ring))

end UniqueCFT.Report.Restart
end
