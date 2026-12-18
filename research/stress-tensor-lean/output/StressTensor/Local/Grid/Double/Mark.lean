module

public import StressTensor.Local.Grid.Double.Basic
public import UniqueCFT.Observation.CellLaw
import Mathlib.Tactic.Ring

/-! A fair binary mark on each physical point realizes two orthogonal
copies of the physical L² space. Forgetting all marks preserves every
configuration measure, including the order-zero one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Double

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Sampling
open scoped RealInnerProductSpace

abbrev Marked := Bool × Point 2

def coin : Measure Bool := finiteLaw (fun _ : Bool => 1/2)

instance coin_probability : IsProbabilityMeasure coin :=
  finiteLaw_probability (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])

def window (R : ℝ) : Measure Marked := coin.prod (localVolume R)

instance window_finite (R : ℝ) : IsFiniteMeasure (window R) := by
  unfold window
  infer_instance

abbrev tuple (R : ℝ) (k : ℕ) := Measure.pi (fun _ : Fin k => window R)

def forget {k : ℕ} (x : Fin k → Marked) : Config 2 k := fun i => (x i).2

theorem forget_preserving (R : ℝ) (k : ℕ) :
    MeasurePreserving forget (tuple R k) (configurationVolume R k) :=
  measurePreserving_pi (fun _ : Fin k => window R) (fun _ => localVolume R)
    (f := fun _ => Prod.snd) (fun _ => measurePreserving_snd)

def combine (f g : Point 2 → ℝ) (x : Marked) := Real.sqrt 2 * if x.1 then f x.2 else g x.2

theorem combine_measurable {f g : Point 2 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (combine f g) :=
  measurable_const.mul (Measurable.ite
    (measurable_fst (measurableSet_singleton true)) (hf.comp measurable_snd)
      (hg.comp measurable_snd))

variable {R : ℝ} {f g f' g' : Point 2 → ℝ}

theorem combine_mem (hf : Measurable f) (hg : Measurable g)
    (h₁ : MemLp f 2 (localVolume R)) (h₂ : MemLp g 2 (localVolume R)) :
    MemLp (combine f g) 2 (window R) := by
  have hp : MeasurePreserving Prod.snd (window R) (localVolume R) := measurePreserving_snd
  have hh := ((h₁.norm.add h₂.norm).comp_measurePreserving hp).const_mul (Real.sqrt 2)
  refine hh.mono' (combine_measurable hf hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [combine,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change _ ≤ ‖f x.2‖ + ‖g x.2‖
  split
  · exact le_add_of_nonneg_right (norm_nonneg _)
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem combine_integral
    (hi : Integrable (fun x => combine f g x * combine f' g' x) (window R)) :
    (∫ x, combine f g x * combine f' g' x ∂window R) =
      (∫ x, f x * f' x ∂localVolume R) + (∫ x, g x * g' x ∂localVolume R) := by
  rw [window,integral_prod _ hi,coin,integral_finiteLaw (fun _ => by norm_num),
    Fintype.sum_bool]
  simp only [combine,ite_true,Bool.false_eq_true,ite_false,
    mul_mul_mul_comm (Real.sqrt 2) _ (Real.sqrt 2),Real.mul_self_sqrt zero_le_two,
    integral_const_mul]
  ring

end StressTensor.Local.Grid.Double
