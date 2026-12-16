module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryKernel
import OSReconstruction.SCV.FourierLaplaceCore
import OSReconstruction.SchwartzSeminormCompat

/-! The one-dimensional Paley cutoff, continuous as a Schwartz test at
every strictly positive height. The Taylor remainder estimate controls
all seminorms, including for changes in imaginary time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open Filter SCV
open scoped Topology SchwartzMap

def upperLine (z : ℂ) : TestLine :=
  if hz : 0 < z.im then schwartzPsiZ z hz else 0

theorem upperLine_continuous {z : ℂ} (hz : 0 < z.im) : ContinuousAt upperLine z := by
  let r : ℂ → TestLine := fun w =>
    if hw : ‖w-z‖ ≤ z.im / 2 ∧ ‖w-z‖ ≤ 1 then
      schwartzPsiZExpTaylorLinearRemainderQuot z hz (w-z) hw.1 hw.2 else 0
  have hw : Tendsto (fun w : ℂ => w-z) (𝓝 z) (𝓝 0) :=
    by simpa using (show Continuous (fun w : ℂ => w-z) by fun_prop).tendsto z
  have hnear : ∀ᶠ w : ℂ in 𝓝 z, ‖w-z‖ ≤ z.im / 2 ∧ ‖w-z‖ ≤ 1 := by
    have ht : Tendsto (fun w : ℂ => ‖w-z‖) (𝓝 z) (𝓝 0) := by simpa using hw.norm
    exact (ht.eventually (ge_mem_nhds (half_pos hz))).and
      (ht.eventually (ge_mem_nhds zero_lt_one))
  have hr : Tendsto r (𝓝 z) (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ ℝ ℂ).tendsto_nhds]
    rintro ⟨k,n⟩ ε hε
    obtain ⟨C,_,hC⟩ := schwartzPsiZExpTaylorLinearRemainderQuot_seminorm_le z hz k n
    have ht : Tendsto (fun w : ℂ => C * ‖w-z‖) (𝓝 z) (𝓝 0) :=
      by simpa using hw.norm.const_mul C
    filter_upwards [hnear, ht.eventually (gt_mem_nhds hε)] with w hn hε'
    rw [SchwartzMap.schwartzSeminormFamily_apply', sub_zero]
    unfold r
    rw [dite_eq_left hn]
    exact (hC _ hn.1 hn.2).trans_lt hε'
  let D := (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ => Complex.I * (ξ : ℂ))) (schwartzPsiZ z hz)
  have hl := ((hw.smul hr).add (hw.smul_const D)).add_const (upperLine z)
  rw [zero_smul, zero_smul, zero_add, zero_add] at hl
  apply hl.congr'
  filter_upwards [hnear, Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)]
    with w hn hpos
  have htemp : (fun ξ : ℝ => Complex.I * (ξ : ℂ)).HasTemperateGrowth := by fun_prop
  have he : upperLine w - upperLine z - (w-z) • D = (w-z) • r w := by
    unfold r
    rw [upperLine, dite_eq_left hpos, upperLine, dite_eq_left hz, dite_eq_left hn]
    apply SchwartzMap.ext
    intro ξ
    have heq : z + (w-z) = w := by abel
    simpa only [D, sub_apply, smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply htemp, schwartzPsiZ_apply,
      schwartzPsiZExpTaylorLinearRemainderQuot_apply, heq] using
        psiZ_sub_sub_deriv_eq_smul_remainder z (w-z) ξ
  exact ((sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp he))).symm

def lineFactor (t c : ℝ) := upperLine ((t : ℂ) + (c : ℂ) * Complex.I)

theorem lineFactor_apply (t : ℝ) {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    lineFactor t c p = realPhase t p * damping c p := by
  rw [lineFactor, upperLine, dite_eq_left (by simpa using hc), schwartzPsiZ_apply,
    psiZ_eq_exp_of_nonneg hp, realPhase, damping, ← Complex.exp_add]
  congr 1
  linear_combination ((c : ℂ) * (p : ℂ)) * Complex.I_sq

theorem lineFactor_continuous {t c : ℝ} (hc : 0 < c) :
    ContinuousAt (fun z : ℝ × ℝ => lineFactor z.1 z.2) (t,c) := by
  let f := fun z : ℝ × ℝ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  have h : 0 < (f (t,c)).im := by simpa [f] using hc
  exact (upperLine_continuous h).comp (f := f) (by unfold f; fun_prop)

end UniqueCFT.GNS.Spectrum.Wick
end
