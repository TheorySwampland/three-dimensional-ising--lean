module

public import UniqueCFT.Observation.Entropy.Interpolation
public import UniqueCFT.Observation.Entropy
import Mathlib.Tactic.Ring

/-!
Nonnegative integral bounds for erasing one block of observations. Keeping
integrability explicit avoids treating the default zero integral of a
nonintegrable function as a valid moment estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open MeasureTheory Real Filter UniqueCFT.Observation

variable {X : Type*} [MeasurableSpace X]

/-- A common nonnegative integral bound. -/
structure Bound (μ : Measure X) (f : X → ℝ) (K : ℝ) : Prop where
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  integrable : Integrable f μ
  integral_le : (∫ x, f x ∂μ) ≤ K

variable {μ : Measure X} {f g h : X → ℝ} {K L p q : ℝ}

theorem Bound.mono (hf : Bound μ f K) (hle : K ≤ L) : Bound μ f L :=
  ⟨hf.nonneg, hf.integrable, hf.integral_le.trans hle⟩

theorem Bound.of_rpow (hf : RpowBound μ f p K) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Bound μ (fun x => f x ^ p) K :=
  ⟨hn.mono (fun _ h => Real.rpow_nonneg h _), hf.integrable, hf.integral_le⟩

theorem Bound.of_le (hf : Bound μ f K) (hm : AEMeasurable h μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ h x) (hle : ∀ᵐ x ∂μ, h x ≤ f x) : Bound μ h K := by
  have hi := hf.integrable.mono_nonneg hm.aestronglyMeasurable hn hle
  exact ⟨hn, hi, (integral_mono_ae hi hf.integrable hle).trans hf.integral_le⟩

theorem Bound.average (hf : Bound μ f K) (hg : Bound μ g K) :
    Bound μ (fun x => (f x + g x) / 2) K := by
  refine ⟨?_, (hf.integrable.add hg.integrable).div_const _, ?_⟩
  · filter_upwards [hf.nonneg, hg.nonneg] with x hx hy using
      div_nonneg (add_nonneg hx hy) (by norm_num)
  rw [integral_div, integral_add hf.integrable hg.integrable]
  linarith [hf.integral_le, hg.integral_le]

/-- A common second moment bound controls a product, including when the two
factors are dependent. -/
theorem Bound.mul_of_square (hf : Bound μ (fun x => f x ^ 2) K)
    (hg : Bound μ (fun x => g x ^ 2) K)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Bound μ (fun x => f x * g x) K := by
  have hm (u : X → ℝ) (hu : Bound μ (fun x => u x ^ 2) K)
      (hu₀ : ∀ᵐ x ∂μ, 0 ≤ u x) : AEMeasurable u μ :=
    hu.integrable.aemeasurable.sqrt.congr
      (hu₀.mono fun _ hx => Real.sqrt_sq hx)
  refine (hf.average hg).of_le ((hm _ hf hf₀).mul (hm _ hg hg₀)) ?_ ?_
  · filter_upwards [hf₀, hg₀] with x hx hy using mul_nonneg hx hy
  · exact Eventually.of_forall fun x => by nlinarith [sq_nonneg (f x - g x)]

theorem Bound.one [IsProbabilityMeasure μ] (hK : 1 ≤ K) : Bound μ (fun _ => 1) K :=
  ⟨Eventually.of_forall fun _ => zero_le_one, integrable_const _, by simpa using hK⟩

/-- A density or product of densities with all moment orders in a symmetric
interval available. Products need not be normalized. -/
structure Moments (μ : Measure X) (f : X → ℝ) (p K : ℝ) : Prop where
  positive : ∀ᵐ x ∂μ, 0 < f x
  measurable : AEMeasurable f μ
  bound : ∀ q : ℝ, -p ≤ q → q ≤ p → Bound μ (fun x => f x ^ q) K

theorem Moments.of_density [IsProbabilityMeasure μ] (hf : IsDensity μ f)
    (h1 : RpowBound μ f p K) (h2 : RpowBound μ f (-p) K) : Moments μ f p (1 + K) := by
  refine ⟨hf.positive, hf.integrable.aemeasurable, fun q hq hq' => ?_⟩
  have hn := hf.positive.mono fun _ h => h.le
  rcases le_total 0 q with h | h
  · exact Bound.of_rpow (h1.weaken_exponent hf.integrable.aemeasurable hf.positive
      (Or.inl ⟨h, hq'⟩)) hn
  · exact Bound.of_rpow (h2.weaken_exponent hf.integrable.aemeasurable hf.positive
      (Or.inr ⟨hq, h⟩)) hn

theorem Moments.power_square (hf : Moments μ f p K) (hl : -p ≤ 2 * q) (hr : 2 * q ≤ p) :
    Bound μ (fun x => (f x ^ q) ^ 2) K := by
  have he : (fun x => (f x ^ q) ^ 2) =ᵐ[μ] (fun x => f x ^ (2 * q)) := by
    filter_upwards [hf.positive] with x hx
    rw [sq, ← Real.rpow_add hx, two_mul]
  have h := hf.bound _ hl hr
  exact ⟨Eventually.of_forall fun _ => sq_nonneg _, h.integrable.congr he.symm,
    (integral_congr_ae he).trans_le h.integral_le⟩

theorem Bound.congr (hf : Bound μ f K) (he : f =ᵐ[μ] g) : Bound μ g K := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hf.nonneg, he] with x hx h using hx.trans_eq h
  exact ⟨hn, hf.integrable.congr he, (integral_congr_ae he.symm).trans_le hf.integral_le⟩

theorem Moments.power_product {s t : ℝ} (hf : Moments μ f p K) (hg : Moments μ g q K)
    (hl : -p ≤ 2 * s) (hr : 2 * s ≤ p) (hl' : -q ≤ 2 * t) (hr' : 2 * t ≤ q) :
    Bound μ (fun x => f x ^ s * g x ^ t) K :=
  Bound.mul_of_square (hf.power_square hl hr) (hg.power_square hl' hr')
    (hf.positive.mono fun _ h => Real.rpow_nonneg h.le _)
    (hg.positive.mono fun _ h => Real.rpow_nonneg h.le _)

theorem Moments.mul (hf : Moments μ f p K) (hg : Moments μ g p K)
    (hq : 2 * q ≤ p) : Moments μ (fun x => f x * g x) q K := by
  refine ⟨?_, hf.measurable.mul hg.measurable, ?_⟩
  · filter_upwards [hf.positive, hg.positive] with x hx hy using mul_pos hx hy
  intro t ht ht'
  have hl : -p ≤ 2 * t := by linarith
  have hr : 2 * t ≤ p := by linarith
  apply (hf.power_product hg hl hr hl hr).congr
  filter_upwards [hf.positive, hg.positive] with x hx hy using (Real.mul_rpow hx.le hy.le).symm

/-- One factor can have arbitrarily large values when its weighted second
moment is controlled. This is the mass estimate used in the reverse step. -/
theorem Bound.weighted_product (hf : Bound μ (fun x => f x * h x ^ 2) K)
    (hg : Bound μ (fun x => f x ^ (2 * p - 1) * g x ^ (2 - 2 * p)) K)
    (hf₀ : ∀ᵐ x ∂μ, 0 < f x) (hg₀ : ∀ᵐ x ∂μ, 0 < g x)
    (hh₀ : ∀ᵐ x ∂μ, 0 ≤ h x) (hm : AEMeasurable h μ)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ) :
    Bound μ (fun x => h x * (f x ^ p * g x ^ (1 - p))) K := by
  refine (hf.average hg).of_le (hm.mul ((hfm.pow_const _).mul (hgm.pow_const _))) ?_ ?_
  · filter_upwards [hf₀, hg₀, hh₀] with x hx hy hz
    positivity
  filter_upwards [hf₀, hg₀] with x hx hy
  let a := f x * h x ^ 2
  let b := f x ^ (2 * p - 1) * g x ^ (2 - 2 * p)
  let c := h x * (f x ^ p * g x ^ (1 - p))
  have he : c ^ 2 = a * b := by
    unfold c a b
    rw [mul_pow, mul_pow, sq (f x ^ p), sq (g x ^ (1 - p)),
      ← Real.rpow_add hx, ← Real.rpow_add hy, show p + p = 1 + (2 * p - 1) by ring,
      show 1 - p + (1 - p) = 2 - 2 * p by ring, Real.rpow_add hx, Real.rpow_one]
    ring
  have hn : 0 ≤ a + b := by unfold a b; positivity
  change c ≤ (a + b) / 2
  nlinarith [sq_nonneg (a - b)]

end UniqueCFT.Erasure
end
