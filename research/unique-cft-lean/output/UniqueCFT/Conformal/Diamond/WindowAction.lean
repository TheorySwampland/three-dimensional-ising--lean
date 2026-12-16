module

public import UniqueCFT.Conformal.Diamond.Window
public import UniqueCFT.Conformal.Diamond.Closure
import Mathlib.Tactic.Module

/-! Modular differentiation of a smeared window. The translated diamond
formula is used before integration. After integration all translation
generators have become ordinary derivatives of the compact test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Window

open QFTInfra.Foundation MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : Window E} {R S L : ℝ} {f : Point 2 → ℝ}

/-- The origin, dilation, spacetime displacement and boost contributions
to the special conformal variation at a translated window. -/
def specialSample (w : Window E) (f : Point 2 → ℝ) (S : ℝ) (x : Point 2) : E :=
  w.sample f (w.r.origin S) x + w.sample (weight f 0) w.r.D x +
    (∑ j, w.sample (flux f j) (w.r.P (unit j)) x) +
      w.sample (weight f 1) (w.r.B 0) x + w.sample (weight f 2) (w.r.B 1) x

/-- The same variation after moving the spacetime derivatives to f. -/
def specialField (w : Window E) (f : Point 2 → ℝ) (S : ℝ) : E :=
  w.smear f (w.r.origin S) + w.smear (weight f 0) w.r.D +
    (∑ j, w.field (shiftDerivative (flux f j) (unit j))) +
      w.smear (weight f 1) (w.r.B 0) + w.smear (weight f 2) (w.r.B 1)

theorem integrable_specialSample (w : Window E) (hf : LocalTest f) (S : ℝ) :
    Integrable (w.specialSample f S) :=
  ((((w.integrable_sample hf _).add (w.integrable_sample (hf.weight 0) _)).add
    (integrable_finsetSum _ fun j _ => w.integrable_sample (hf.flux j) _)).add
      (w.integrable_sample (hf.weight 1) _)).add (w.integrable_sample (hf.weight 2) _)

theorem integral_specialSample (w : Window E) (hf : LocalTest f) (S : ℝ) :
    (∫ x, w.specialSample f S x) = w.specialField f S := by
  have hi := w.integrable_sample hf (w.r.origin S)
  have hd := w.integrable_sample (hf.weight 0) w.r.D
  have hj (j : Fin 3) := w.integrable_sample (hf.flux j) (w.r.P (unit j))
  have hs := integrable_finsetSum Finset.univ (fun j _ => hj j)
  have hb := w.integrable_sample (hf.weight 1) (w.r.B 0)
  have hc := w.integrable_sample (hf.weight 2) (w.r.B 1)
  have he (j : Fin 3) := w.smear_translation (hf.flux j) (unit j)
  unfold specialSample specialField
  simp_rw [← he]
  rw [integral_add (((hi.fun_add hd).fun_add hs).fun_add hb) hc, integral_add ((hi.fun_add hd).fun_add hs) hb,
    integral_add (hi.fun_add hd) hs, integral_add hi hd,
    integral_finsetSum _ (fun j _ => hj j)]
  rfl

private theorem flux_expansion (w : Window E) (f : Point 2 → ℝ) (x : Point 2) :
    f x • w.U x (w.r.P (realTimeVector x)) =
      ∑ j, w.sample (flux f j) (w.r.P (unit j)) x := by
  have he := congrArg (fun v => f x • w.U x (w.r.P v)) (unit_expansion (realTimeVector x)).symm
  refine he.trans ?_
  simp only [map_sum, Finset.smul_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [sample, flux, smul_smul, mul_comm]

/-- The complete expression for the modular derivative before smearing. -/
theorem generator_sample (hp : w.r.Pullback L) (hr : 0 < R) (hR : L < 2*R)
    (hs : 0 < S) (hS : L < 2*S) (f : Point 2 → ℝ) (x : Point 2) :
    f x • w.U x (centered w.r.K R (-x)) =
      (R/2) • w.sample f (w.r.P time) x - R⁻¹ • w.specialSample f S x := by
  have he := w.flux_expansion f x
  rw [hp.centered x hr hR hs hS, specialSample, ← he]
  simp only [map_add, map_sub, map_smul, sample, weight]
  module

variable [CompleteSpace E] {M : ModularAction E}

/-- Modular orbit derivative of the full small-window field smear.
The radius R is fixed for the flow and S may be at the window scale. -/
theorem vacuum_window (hg : M.GroupLaw) (hf : LocalTest f) (hp : w.r.Pullback L)
    (hr : 0 < R) (hR : L < 2*R) (hs : 0 < S) (hS : L < 2*S)
    (hw : ∀ x, HasDerivAt (fun t => M.V t (w.U x w.v))
      (w.U x (centered w.r.K R (-x))) 0) :
    HasDerivAt (fun t => M.V t (w.field f))
      ((R/2) • w.field (shiftDerivative f time) - R⁻¹ • w.specialField f S) 0 := by
  have hi := (w.integrable_sample hf (w.r.P time)).fun_smul (R/2)
  have hj := (w.integrable_specialSample hf S).fun_smul R⁻¹
  have hd := hg.integral (w.integrable_sample hf w.v) (hi.sub' hj)
    (Eventually.of_forall fun x => by
      have hx := (hw x).const_smul (f x)
      rw [generator_sample hp hr hR hs hS f x] at hx
      simpa only [sample, map_smul] using! hx)
  rw [integral_sub hi hj, integral_smul, integral_smul, integral_specialSample w hf S] at hd
  rw [← w.smear_translation hf time]
  exact hd

end UniqueCFT.Diamond.Window
end
