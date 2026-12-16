module

public import UniqueCFT.Selection.FiniteArm.Cost
public import UniqueCFT.Entropy.FiniteArm.Net

/-!
# Averaged finite secants

The family F is indexed first by physical radius and then by physical
length. At radius exp s the two lengths in the comparison are 8l exp s
and 4Al exp s. The integrals are formed at fixed strictly positive l.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.FiniteArm
open UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Path

/-- The averaged arm reading L at relative length v. -/
def armMean (α : ℝ) (F : ℝ → ℝ → ℝ) (v : ℝ) :=
  ∫ s, timeKernel α s * secant (F (exp s)) (exp s) v

/-- The strip reference I at twice the physical radius. -/
def stripMean (α : ℝ) (i : ℝ → ℝ) :=
  ∫ s, timeKernel α s * (exp s * i (2 * exp s))

/-- The hypotheses on the straight contacts concern positive lengths
only. No differentiability at zero or uniform linear bound is imposed. -/
structure Arms (α : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ᵐ s : ℝ, ∀ t : ℝ, 0 < t → 0 ≤ F (exp s) t
  slope : ∀ᵐ s : ℝ, AntitoneOn (fun t => F (exp s) t / t) (Ioi 0)
  integrable : ∀ v : ℝ, 0 < v →
    Integrable (fun s => timeKernel α s * secant (F (exp s)) (exp s) v)

variable {α A B C l ε : ℝ} {F : ℝ → ℝ → ℝ} {i G : ℝ → ℝ}

theorem Arms.mean_nonneg (h : Arms α F) (hα : 0 < α) {v : ℝ} (hv : 0 < v) :
    0 ≤ armMean α F v := by
  apply integral_nonneg_of_ae
  filter_upwards [h.nonneg] with s hs
  exact mul_nonneg (timeKernel_nonneg hα s)
    (div_nonneg (hs _ (mul_pos hv (exp_pos _))) hv.le)

theorem Arms.mean_antitone (h : Arms α F) (hα : 0 < α) :
    AntitoneOn (armMean α F) (Ioi 0) := by
  intro u hu v hv huv
  apply integral_mono_ae (h.integrable v hv) (h.integrable u hu)
  filter_upwards [h.slope] with s hs
  exact mul_le_mul_of_nonneg_left (scaled_antitone (exp_pos s) hs hu hv huv)
    (timeKernel_nonneg hα s)

private theorem Arms.linear_mean (h : Arms α F) {v w : ℝ}
    (hv : 0 < v) (hw : 0 < w) (K : ℝ) :
    MeanBound α (fun s => secant (F (exp s)) (exp s) v +
      K * (secant (F (exp s)) (exp s) v - secant (F (exp s)) (exp s) w))
      (armMean α F v + K * (armMean α F v - armMean α F w)) := by
  have hu := h.integrable v hv
  have ht := h.integrable w hw
  have he := (hu.sub ht).const_mul K
  simp only [Pi.sub_apply] at he
  constructor
  · simp only [mul_add, mul_left_comm (timeKernel α _) K, mul_sub (timeKernel α _)]
    exact hu.add he
  · simp only [mul_add, mul_left_comm (timeKernel α _) K, mul_sub (timeKernel α _)]
    rw [integral_add hu he, integral_const_mul, integral_sub hu ht]
    exact le_rfl

/-- Fixed-step inputs. The upper bounds on the short cap and long
rate allow the same local edit budget to be used at every radius. -/
def Step (P : Costs) (F : ℝ → ℝ → ℝ) (i G : ℝ → ℝ) (A l ε : ℝ) : Prop :=
  ∀ᵐ s : ℝ, ∃ (d : Path → Path → ℝ) (J : Path → ℝ) (b : ℝ),
    Fixed d J (F (exp s)) (2*l*exp s) b ∧
    net d J (pulses period) ≤
      3 * shortCost (F (exp s)) (A * (2*l*exp s)) + 4 * P.short G l ε s ∧
    2 * exp s * b ≤ -(2 * exp s * i (2 * exp s)) + P.cap G l ε s

variable {P : Costs}

theorem Step.pointwise (h : Step P F i G A l ε) (hF : Arms α F)
    (hl : 0 < l) (hA : 4 ≤ A) :
    ∀ᵐ s : ℝ, exp s * i (2 * exp s) ≤ secant (F (exp s)) (exp s) (8*l) +
      (3*A/2) * (secant (F (exp s)) (exp s) (8*l) -
        secant (F (exp s)) (exp s) (4*A*l)) + P.rateError G l ε s := by
  filter_upwards [h,hF.slope] with s hs hm
  obtain ⟨d,J,b,hf,hw,hb⟩ := hs
  rw [Costs.rateError, ← add_assoc]
  exact finite_rate_of_net (exp_pos s) hl hA hf hw hm hb

/-- The integrated inequality with three absorbed error terms. -/
theorem Step.average (h : Step P F i G A l ε) (hF : Arms α F)
    (hi : MeanBound α (fun s => exp s * i (2*exp s)) C)
    (hb : Budget α B G) (hα : α < 1/4)
    (hl : 0 < l) (hl' : l ≤ 1) (he : Guard l ε) (hA : 4 ≤ A) :
    stripMean α i ≤ armMean α F (8*l) +
      (3*A/2) * (armMean α F (8*l) - armMean α F (4*A*l)) +
      P.constant α B * l ^ exponent α := by
  have hmain := hF.linear_mean (show 0 < 8*l by positivity)
    (show 0 < 4*A*l by positivity) (3*A/2)
  have htot := hmain.add (P.mean_error hb hα hl hl' he)
  refine (integral_mono_ae hi.integrable htot.integrable ?_).trans htot.upper
  filter_upwards [h.pointwise hF hl hA] with s hs
  exact mul_le_mul_of_nonneg_left hs (timeKernel_nonneg hb.positive _)

end UniqueCFT.Selection.FiniteArm
end
