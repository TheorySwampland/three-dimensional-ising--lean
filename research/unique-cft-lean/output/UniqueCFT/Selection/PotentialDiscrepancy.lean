module

public import UniqueCFT.Selection.PotentialPair
public import UniqueCFT.Selection.PotentialSquareMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The smoothed isolated pressure difference at a single opening
controls the same discrepancy at the two physical radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder MeasureTheory Set Real Loop

variable {S : Finset Site → ℝ} {M α a b β t : ℝ}

def discLog (S : Finset Site → ℝ) (β t : ℝ) := discrepancy S (exp t) β

theorem discLog_measurable (S : Finset Site → ℝ) (hb : 0 < β) :
    Measurable (discLog S β) := by
  have hr : Measurable (fun z : ℝ × ℝ => exp z.1) := measurable_exp.comp measurable_fst
  have hy : Measurable (fun z : ℝ × ℝ => rise (exp z.1) z.2) := by unfold rise; fun_prop
  have hm (γ : ℝ) : Measurable (fun z : ℝ × ℝ =>
      TwoSided.pressure S (left (exp z.1) γ) (-point (exp z.1) γ (rise (exp z.1) z.2))) :=
    TwoSided.measurable_pressure S (measurable_left hr measurable_const)
      (measurable_point hr measurable_const hy).neg
  have hu := (measurable_sin.comp measurable_snd).mul ((hm β).sub (hm (β/2)))
  unfold discLog
  simp only [discrepancy, isolated, sub_sub_sub_cancel_left,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ β / 4)]
  exact (measurable_exp.pow_const 2).mul hu.stronglyMeasurable.integral_prod_right.measurable

def discFactor (α a b : ℝ) := 2 * multiplier a b * squareFactor α a b

theorem discFactor_pos (α a b : ℝ) : 0 < discFactor α a b :=
  mul_pos (mul_pos two_pos (multiplier_pos _ _)) (squareFactor_pos _ _ _)

def discPair (S : Finset Site → ℝ) (α a b β t : ℝ) (z : (ℝ × ℝ) × ℝ) :=
  timeKernel α (z.2 - t) * (multiplier a b *
    (discrepancy S (exp z.2 * exp z.1.1) β + discrepancy S (exp z.2 * exp z.1.2) β))

theorem pair_average (h : StripEntropy S M) (hα : 0 < α) (hab : a < b)
    (hb : β ∈ Ioo 0 π) (hi : Weighted α (discLog S β) t) :
    Integrable (discPair S α a b β t) (radiusLaw a b) ∧
      (∫ z, discPair S α a b β t z ∂radiusLaw a b) ≤
        discFactor α a b * smooth α (discLog S β) t := by
  have hm := discLog_measurable S hb.1
  have hn (s : ℝ) : 0 ≤ discLog S β s := discrepancy_nonneg h (exp_pos _) hb.1 hb.2
  obtain ⟨hl,hl'⟩ := hi.square hα hm hn hab measurable_fst
    ((labelSquare.interior a b).mono fun _ hz => hz.1)
  obtain ⟨hr,hr'⟩ := hi.square hα hm hn hab measurable_snd
    ((labelSquare.interior a b).mono fun _ hz => hz.2)
  have he : discPair S α a b β t = fun z => multiplier a b *
      (squareSignal α t (discLog S β) Prod.fst z + squareSignal α t (discLog S β) Prod.snd z) := by
    funext z
    simp only [discPair, squareSignal, discLog, exp_add]
    ring
  rw [he]
  refine ⟨(hl.add hr).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hl hr,discFactor]
  exact (mul_le_mul_of_nonneg_left (add_le_add hl' hr') (multiplier_pos a b).le).trans_eq
    (by ring)

end UniqueCFT.Selection.WingMotion
end
