module

public import StressTensor.Local.Update
public import UniqueCFT.Observation.MixtureInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite integrals with explicit upper bounds. The same bookkeeping is
used for Gaussian reference measures and for the true low report. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture

variable {X : Type*} [MeasurableSpace X]

structure IntegralBound (μ : Measure X) (f : X → ℝ) (c : ℝ) : Prop where
  integrable : Integrable f μ
  le : (∫ x, f x ∂μ) ≤ c

namespace IntegralBound

variable {μ : Measure X} {f g : X → ℝ} {a b c : ℝ}

theorem relax (h : IntegralBound μ f a) (ha : a ≤ b) : IntegralBound μ f b :=
  ⟨h.integrable, h.le.trans ha⟩

theorem add (h : IntegralBound μ f a) (k : IntegralBound μ g b) :
    IntegralBound μ (fun x => f x + g x) (a+b) :=
  ⟨h.integrable.add k.integrable,
    (integral_add h.integrable k.integrable).trans_le (add_le_add h.le k.le)⟩

theorem scale (h : IntegralBound μ f a) (hc : 0 ≤ c) :
    IntegralBound μ (fun x => c * f x) (c * a) :=
  ⟨h.integrable.const_mul c, (integral_const_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left h.le hc)⟩

theorem mono (h : IntegralBound μ f a) (hm : Measurable g)
    (hg : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ f x) : IntegralBound μ g a := by
  have hi := h.integrable.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (hg x)).trans_le (hle x))
  exact ⟨hi, (integral_mono hi h.integrable hle).trans h.le⟩

theorem mono' (h : IntegralBound μ f a) (hg : Integrable g μ)
    (hle : ∀ x, g x ≤ f x) : IntegralBound μ g a :=
  ⟨hg, (integral_mono hg h.integrable hle).trans h.le⟩

theorem constant (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) :
    IntegralBound μ (fun _ => c) c :=
  ⟨integrable_const _, by simp⟩

theorem sum {ι : Type*} [Fintype ι] (f : ι → X → ℝ) (b : ι → ℝ)
    (h : ∀ i, IntegralBound μ (f i) (b i)) :
    IntegralBound μ (fun x => ∑ i, f i x) (∑ i, b i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).integrable),
    (integral_finsetSum _ (fun i _ => (h i).integrable)).trans_le
      (Finset.sum_le_sum fun i _ => (h i).le)⟩

theorem under_density {p : X → ℝ} (hp : IsDensity μ p)
    (h : IntegralBound μ (fun x => p x * f x) c) :
    IntegralBound (densityMeasure μ p) f c :=
  ⟨(hp.integrable_densityMeasure_iff _).mpr h.integrable, (hp.integral_densityMeasure _).trans_le h.le⟩

theorem of_density {p : X → ℝ} (hp : IsDensity μ p)
    (h : IntegralBound (densityMeasure μ p) f c) :
    IntegralBound μ (fun x => p x * f x) c :=
  ⟨(hp.integrable_densityMeasure_iff _).mp h.integrable,
    (hp.integral_densityMeasure _).symm.trans_le h.le⟩

theorem of_isDensity (h : IsDensity μ f) : IntegralBound μ f 1 :=
  ⟨h.integrable, h.integral_eq_one.le⟩

theorem fourth (h : RpowBound μ f 4 c) : IntegralBound μ (fun x => f x ^ 4) c := by
  have he (x : X) : f x ^ (4 : ℝ) = f x ^ (4 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (f x) 4
  exact ⟨by simpa only [he] using h.integrable, by simpa only [he] using h.integral_le⟩

theorem inv_fourth (h : RpowBound μ f (-4) c) (hf : ∀ x, 0 < f x) :
    IntegralBound μ (fun x => (f x)⁻¹ ^ 4) c := by
  have he (x : X) : f x ^ (-(4 : ℝ)) = (f x)⁻¹ ^ (4 : ℕ) := by
    rw [Real.rpow_neg (hf x).le, inv_pow]
    exact congrArg Inv.inv (by exact_mod_cast Real.rpow_natCast (f x) 4)
  exact ⟨by simpa only [he] using h.integrable, by simpa only [he] using h.integral_le⟩

end IntegralBound

end StressTensor.Affine.Translation
end
