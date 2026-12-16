module

public import UniqueCFT.Lattice.Report.Collar.Evidence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize two arbitrary exterior likelihoods separately on the
same spin cylinder. The comparison is uniform over all pin values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A B P S T : Finset Site}
    {X Y G F H : SpinConfiguration → ℝ} {ε : ℝ}

variable {ι : Type*} {I : Finset ι} {L : ι → Finset Site} {e : ι → ℝ}
    {p : SpinConfiguration → ℝ} {η : ℝ}

def pin (a : Pattern A) (σ : SpinConfiguration) : ℝ :=
  if readPattern A σ = a then 1 else 0

lemma pin_local (a : Pattern A) : SpinLocal A (pin a) := by
  intro σ τ h
  have he : readPattern A σ = readPattern A τ := funext fun i => h _ i.property
  simp only [pin, he]

lemma pin_nonneg (a : Pattern A) (σ : SpinConfiguration) : 0 ≤ pin a σ := by
  unfold pin
  split <;> norm_num

lemma pin_integral (a : Pattern A) (F : SpinConfiguration → ℝ) :
    (∫ σ, F σ * pin a σ ∂ν.val.toMeasure) = ∫ σ in cylinder a, F σ ∂ν.val.toMeasure := by
  rw [← integral_indicator (measurableSet_cylinder a)]
  exact integral_congr_ae (ae_of_all _ fun σ => by
    by_cases h : readPattern A σ = a <;> simp [pin, Set.indicator, Entropy.cylinder, h])

lemma pin_test (a : Pattern A) (X H : SpinConfiguration → ℝ) :
    (∫ σ, X σ * (pin a σ * H σ) ∂ν.val.toMeasure) =
      ∫ σ in cylinder a, X σ * H σ ∂ν.val.toMeasure := by
  rw [← pin_integral ν a]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

def givenPins (a : Pattern A) (X H : SpinConfiguration → ℝ) : ℝ :=
  (∫ σ in cylinder a, X σ * H σ ∂ν.val.toMeasure) / (∫ σ in cylinder a, X σ ∂ν.val.toMeasure)

def normalizedAt (a : Pattern A) (X : SpinConfiguration → ℝ) (σ : SpinConfiguration) : ℝ :=
  X σ / (∫ τ in cylinder a, X τ ∂ν.val.toMeasure)

lemma normalizedAt_test (a : Pattern A) (X H : SpinConfiguration → ℝ) :
    (∫ σ, normalizedAt ν a X σ * (pin a σ * H σ) ∂ν.val.toMeasure) =
      givenPins ν a X H := by
  rw [pin_test ν a, givenPins]
  simp only [normalizedAt, div_mul_eq_mul_div, integral_div]

lemma normalizedAt_const (a : Pattern A)
    (hx : 0 < ∫ σ in cylinder a, X σ ∂ν.val.toMeasure) (lh : SpinLocal A H) :
    (∫ σ, normalizedAt ν a X σ * (pin a σ * H σ) ∂ν.val.toMeasure) = H (extendSpin A a) := by
  rw [normalizedAt_test, givenPins]
  have he (σ : SpinConfiguration) (hσ : σ ∈ cylinder a) : H σ = H (extendSpin A a) := by
    change readPattern A σ = a at hσ
    rw [← hσ]
    exact (lh.factor σ).symm
  rw [setIntegral_congr_fun (measurableSet_cylinder a)
    (g := fun σ => X σ * H (extendSpin A a)) (fun σ hσ => congrArg (X σ * ·) (he σ hσ)),
    integral_mul_const, mul_comm, mul_div_cancel_right₀ _ hx.ne']

theorem compare_pins (a : Pattern A) (lx : SpinLocal T X) (ly : SpinLocal T Y)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ)
    (hx' : 0 < ∫ σ in cylinder a, X σ ∂ν.val.toMeasure)
    (hy' : 0 < ∫ σ in cylinder a, Y σ ∂ν.val.toMeasure)
    (he : ∀ i ∈ I, 0 ≤ e i) (ho : ∀ i ∈ I, BoxOdds (L i) T (e i))
    (hη : 0 < η) (hcost : ∑ i ∈ I, (2 * e i)^2 ≤ η^2)
    (lh : SpinLocal (A ∪ I.biUnion L) H) (hh : ∀ σ, |H σ| ≤ 1) :
    |givenPins ν a X H - givenPins ν a Y H| ≤ 2 * η := by
  have hlx : SpinLocal T (normalizedAt ν a X) :=
    fun σ τ h => congrArg (· / _) (lx σ τ h)
  have hly : SpinLocal T (normalizedAt ν a Y) :=
    fun σ τ h => congrArg (· / _) (ly σ τ h)
  have hzero (f : SpinConfiguration → ℝ) (hf : SpinLocal A f) :=
    (normalizedAt_const ν a hx' hf).trans (normalizedAt_const ν a hy' hf).symm
  have hn := normalizedAt_const ν a hx' (H := fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at hn
  rw [← normalizedAt_test, ← normalizedAt_test]
  exact compare_normalized ν hlx hly (fun σ => div_nonneg (hx σ) hx'.le)
    (fun σ => div_nonneg (hy σ) hy'.le) (pin_local a) (pin_nonneg a) hzero hn he ho hη hcost lh hh

end UniqueCFT.Report.Collar
end
