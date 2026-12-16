module

public import UniqueCFT.Lattice.Signed.Prediction

/-!
# Removing the spin-even contribution

A pair of local readings may be replaced by their odd parts at the
cost of one even covariance. Oddness is needed only when invoking the
finite magnetic approximation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit

def spinL1 (ν : CriticalState) (F : SpinConfiguration → ℝ) :=
  ∫ σ, |F σ| ∂ν.val.toMeasure

def oddPart (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  (F σ - F (fun i => !σ i)) / 2

variable {U V : Finset Site} {F G H J : SpinConfiguration → ℝ} (ν : CriticalState)

theorem spinL1_nonneg (F : SpinConfiguration → ℝ) : 0 ≤ spinL1 ν F :=
  integral_nonneg fun _ => abs_nonneg _

theorem spinL1_le_one (lf : SpinLocal U F) (hf : ∀ σ, |F σ| ≤ 1) :
    spinL1 ν F ≤ 1 := by
  simpa [spinL1] using integral_mono (lf.abs.integrable ν.val) (integrable_const (1:ℝ)) hf

theorem spinL1_sub_bound (lf : SpinLocal U F) (lg : SpinLocal V G) :
    spinL1 ν G ≤ spinL1 ν F + spinL1 ν (fun σ => F σ-G σ) := by
  have hl := (lf.mono (Finset.subset_union_left (s₂ := V))).sub
    (lg.mono Finset.subset_union_right)
  unfold spinL1
  rw [← integral_add (lf.abs.integrable ν.val) (hl.abs.integrable ν.val)]
  refine integral_mono (lg.abs.integrable ν.val)
    ((lf.abs.integrable ν.val).add (hl.abs.integrable ν.val)) ?_
  intro σ
  simpa only [Pi.add_apply, sub_sub_cancel] using abs_sub (F σ) (F σ - G σ)

theorem spinCov_sub_left (lf : SpinLocal U F) (lg : SpinLocal U G) (lh : SpinLocal V H) :
    spinCov ν (fun σ => F σ - G σ) H = spinCov ν F H - spinCov ν G H := by
  unfold spinCov
  simp only [sub_mul]
  rw [integral_sub ((lf.product lh).integrable ν.val) ((lg.product lh).integrable ν.val),
    integral_sub (lf.integrable ν.val) (lg.integrable ν.val)]
  ring

theorem spinCov_sub_right (lf : SpinLocal U F) (lh : SpinLocal V H) (lj : SpinLocal V J) :
    spinCov ν F (fun σ => H σ - J σ) = spinCov ν F H - spinCov ν F J := by
  rw [spinCov_symm,spinCov_sub_left ν lh lj lf,spinCov_symm ν H,spinCov_symm ν J]

theorem SpinLocal.oddPart (lf : SpinLocal U F) : SpinLocal U (Mixing.oddPart F) :=
  fun _ _ h => congrArg (fun t => t / 2) ((lf.sub lf.reversal) _ _ h)

theorem oddPart_odd (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :
    oddPart F (fun i => !σ i) = -oddPart F σ := by
  simp only [oddPart,Bool.not_not]
  ring

theorem oddPart_bounded (hf : ∀ σ, |F σ| ≤ 1) (σ : SpinConfiguration) :
    |oddPart F σ| ≤ 1 := by
  rw [oddPart,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ two_pos]
  exact (abs_sub _ _).trans (by linarith only [hf σ,hf (fun i => !σ i)])

theorem spinCov_oddParts (lf : SpinLocal U F) (lh : SpinLocal V H) :
    spinCov ν F H - spinCov ν (oddPart F) (oddPart H) = spinCov ν (evenPart F) H := by
  have hcancel : spinCov ν (oddPart F) (evenPart H) = 0 := by
    have he := (lf.oddPart.product lh.evenPart).integral_reversal ν
    simp only [oddPart_odd,evenPart_even,neg_mul,integral_neg] at he
    have he' := lf.oddPart.integral_reversal ν
    simp only [oddPart_odd,integral_neg] at he'
    have hz : (∫ σ, oddPart F σ ∂ν.val.toMeasure) = 0 := by linarith only [he']
    rw [spinCov,hz,zero_mul,sub_zero]
    linarith only [he]
  have hid (G : SpinConfiguration → ℝ) : oddPart G = fun σ => G σ - evenPart G σ := by
    funext σ
    unfold evenPart oddPart
    ring
  rw [hid H,spinCov_sub_right ν lf.oddPart lh lh.evenPart,hcancel,sub_zero,hid F,
    spinCov_sub_left ν lf lf.evenPart lh,sub_sub_cancel]

end UniqueCFT.Mixing
end
