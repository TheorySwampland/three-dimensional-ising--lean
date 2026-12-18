module

public import StressTensor.Affine.Posterior.Mask
public import StressTensor.Affine.Collision.Weight
public import StressTensor.Affine.Locality.Posterior
public import StressTensor.Local.Screen.Perturbation
import Mathlib.Tactic.Ring

/-! Turn a relative change of an exterior spin record into an admissible
bounded reweighting of the exact outer posterior. The zero-error case
uses the unmodified probability measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation
open UniqueCFT.Entropy (Pattern readPattern)
open UniqueCFT.Observation.Mixture
open StressTensor.Local.Screen
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {D I : Finset Site} (ν : CriticalState) (b c : Site → ℝ)

def outside (B : Finset ↥D) (b : Site → ℝ) := Amplified.mask Bᶜ b

@[simp] theorem outside_apply (B : Finset ↥D) (i : ↥D) :
    outside B b i.val = if i ∈ B then 0 else b i.val := by
  simp [outside]

theorem outside_signal (B : Finset ↥D) (ω : State D) :
    signal D (outside B b) ω = select B 0 (signal D b ω) := by
  exact (Posterior.complement_signal B b ω).symm

theorem outerPrior_eq (B : Finset ↥D) :
    Norm.outerPrior ν D b B = posterior (prior ν D) (signal D (outside B b)) := by
  rw [Norm.outerPrior, show signal D (outside B b) = _ from funext (outside_signal b B)]

theorem expect_read (y : Space D) (f : State D → ℝ) :
    expect ν D b y (fun σ => f (readPattern (stencil D) σ)) =
      ∑ ω, posterior (prior ν D) (signal D b) y ω * f ω := by
  change _ = mean (prior ν D) (signal D b) f y
  rw [mean_eq_div, Pi.div_apply, expect, likelihood_density]
  congr 1
  have h := integral_state ν D (fun ω => f ω * Gaussian.kernel (signal D b ω) y)
  simpa only [signal_read, likelihood, density, Pi.mul_apply, mul_assoc] using h

def restrictRecord (hI : I ⊆ stencil D) (ω : State D) : Pattern I :=
  fun i => ω ⟨i.val, hI i.property⟩

def tilt (hI : I ⊆ stencil D) (y z : Space D) (d : ℝ) (ω : State D) : ℝ :=
  1 + delta ν D b c I y z (restrictRecord hI ω) / d

variable {ν b c} {y z : Space D} {d : ℝ} (hI : I ⊆ stencil D)

theorem tilt_interval (h : Relative ν I b c y z d) (hd : 0 ≤ d) (ω : State D) :
    0 ≤ tilt ν b c hI y z d ω ∧ tilt ν b c hI y z d ω ≤ 2 := by
  rcases hd.eq_or_lt with he | hd
  · simp [tilt, ← he]
  have hδ := abs_delta_le ν D b c I y z h (restrictRecord hI ω)
  have ht : |delta ν D b c I y z (restrictRecord hI ω) / d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact hδ
  unfold tilt
  exact ⟨by linarith only [(abs_le.mp ht).1], by linarith only [(abs_le.mp ht).2]⟩

theorem tilt_mul (h : Relative ν I b c y z d) (ω : State D) :
    d * (tilt ν b c hI y z d ω - 1) = delta ν D b c I y z (restrictRecord hI ω) := by
  rw [tilt, add_sub_cancel_left]
  by_cases hd : d = 0
  · have hδ := abs_delta_le ν D b c I y z h (restrictRecord hI ω)
    rw [hd] at hδ
    rw [hd, zero_mul, abs_nonpos_iff.mp hδ]
  exact mul_div_cancel₀ _ hd

theorem tilt_total (ν : CriticalState) (b c : Site → ℝ) (y z : Space D) (d : ℝ) :
    ∑ ω, posterior (prior ν D) (signal D b) y ω * tilt ν b c hI y z d ω = 1 := by
  have hδ : ∑ ω, posterior (prior ν D) (signal D b) y ω *
      delta ν D b c I y z (restrictRecord hI ω) = 0 := by
    rw [← expect_read]
    exact delta_centered ν D b c I y z
  simp only [tilt, mul_add, mul_one, ← mul_div_assoc, Finset.sum_add_distrib,
    ← Finset.sum_div, hδ, zero_div, add_zero]
  exact sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D) _

variable {Y : Type*} [MeasurableSpace Y] {U V : Y → Space D} {e : Y → ℝ}

theorem reweight {s : ℕ} {l : ℝ} {x : Site}
    (haway : ∀ i ∈ I, l * s ≤ (latticeRadius (i - x) : ℝ))
    (hU : Measurable U) (hV : Measurable V) (he : Measurable e) (he' : ∀ a, 0 ≤ e a)
    (h : ∀ a, Relative ν I (outside (Norm.patch D s l x) b) c (U a) (V a) (e a)) :
    Collision.Reweight ν D b s l x U
      (fun a => tilt ν (outside (Norm.patch D s l x) b) c hI (U a) (V a) (e a)) := by
  refine ⟨fun ω => ?_, fun a ω => (tilt_interval hI (h a) (he' a) ω).1,
    fun a ω => (tilt_interval hI (h a) (he' a) ω).2, fun a => ?_, ?_⟩
  · exact measurable_const.add (((measurable_delta ν D _ c I (restrictRecord hI ω)).comp
      (hU.prodMk hV)).div he)
  · rw [outerPrior_eq]
    exact tilt_total hI ν _ c (U a) (V a) (e a)
  intro a ω ω' hw
  have hr : restrictRecord hI ω = restrictRecord hI ω' :=
    funext fun i => hw ⟨i.val, hI i.property⟩ (haway i.val i.property)
  rw [tilt, tilt, hr]

end StressTensor.Affine.Locality
end
