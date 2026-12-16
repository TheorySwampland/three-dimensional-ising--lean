module

public import UniqueCFT.Entropy.Inner.Reflection
import Mathlib.Tactic.Linarith

/-! For a reflection-invariant entropy, both halves of a cap have the
same charge. The angular profile on a quarter circle includes the factor
of two from this folding. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real
variable {S : Finset Site → ℝ} {c ε r v θ : ℝ} {w : ℝ → ℝ}

/-- Charge density of both cap halves at the same acute angle. -/
def capProfile (S : Finset Site → ℝ) (r v θ : ℝ) := 2 * capCharge S r v θ

/-- Infinite-arm charge density with the same normalization. -/
def fullProfile (S : Finset Site → ℝ) (r θ : ℝ) := 2 * fullCharge S r θ

theorem fullCharge_abs_le (hb : SiteBound S c) (r θ : ℝ) :
    |fullCharge S r θ| ≤ r^2 * (2*c) := by
  have hu (n : ℕ) := (abs_le.mp (capCharge_abs_le hb r n θ)).2
  have hbdd : BddAbove (Set.range (fun n : ℕ => capCharge S r n θ)) :=
    ⟨_, by rintro _ ⟨n,rfl⟩; exact hu n⟩
  exact abs_le.mpr ⟨(abs_le.mp (capCharge_abs_le hb r (0 : ℕ) θ)).1.trans
    (le_ciSup hbdd 0), ciSup_le hu⟩

theorem integrable_fullCharge (hb : SiteBound S c) (hm : Mask (angleMask w) ε) (r : ℝ) :
    IntegrableOn (fun θ => foldedWeight w θ * fullCharge S r θ) (Ioo 0 π) := by
  refine Integrable.of_bound ((measurable_foldedWeight hm).mul
    (measurable_fullCharge S r)).aestronglyMeasurable (r^2 * (2*c)) ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hm.abs_le_one 1 _)).trans
    (fullCharge_abs_le hb _ _)

private theorem integral_double {g : ℝ → ℝ} (hi : IntegrableOn g (Ioo 0 π))
    (he : ∀ θ, g (π-θ) = g θ) :
    (∫ θ in Ioo 0 π, g θ) = 2 * ∫ θ in Ioo 0 (π/2), g θ := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hi
  change IntegrableOn g (Ioc 0 π) at hi
  have hl : IntervalIntegrable g volume 0 (π/2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos pi_pos).le).mpr
      (hi.mono_set (Ioc_subset_Ioc_right (half_le_self pi_pos.le)))
  have hr : IntervalIntegrable g volume (π/2) π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_le_self pi_pos.le)).mpr
      (hi.mono_set (Ioc_subset_Ioc_left (half_pos pi_pos).le))
  have hd := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) g π
  simp only [he, sub_zero, sub_half] at hd
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le pi_pos.le,
    ← intervalIntegral.integral_of_le (half_pos pi_pos).le,
    ← intervalIntegral.integral_add_adjacent_intervals hl hr, ← hd, two_mul]

theorem foldedWeight_reflect (w : ℝ → ℝ) (θ : ℝ) :
    foldedWeight w (π-θ) = foldedWeight w θ := by
  simp only [foldedWeight, angleMask, tipAngle, capPoint_im, cos_pi_sub, mul_neg, abs_neg]

private theorem integral_fold {g : ℝ → ℝ}
    (hi : IntegrableOn (fun θ => foldedWeight w θ * g θ) (Ioo 0 π))
    (he : ∀ θ, g (π-θ) = g θ) :
    (∫ θ in Ioo 0 π, foldedWeight w θ * g θ) = ∫ θ in Ioo 0 (π/2), w θ * (2 * g θ) := by
  rw [integral_double hi (by intro θ; simp only [foldedWeight_reflect, he]),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  rw [foldedWeight_eq w ⟨hθ.1, hθ.2.trans_le (half_le_self pi_pos.le)⟩,
    min_eq_left (by linarith [hθ.2]), mul_left_comm]

theorem angleMean_half (hs : FlipInvariant S) (hb : SiteBound S c)
    (hm : Mask (angleMask w) ε) (r v : ℝ) :
    angleMean S r w v = ∫ θ in Ioo 0 (π/2), w θ * capProfile S r v θ :=
  integral_fold (integrable_charge hb hm r v) (capCharge_reflect hs r v)

theorem fullMean_half (hs : FlipInvariant S) (hb : SiteBound S c)
    (hm : Mask (angleMask w) ε) (r : ℝ) :
    fullMean S r w = ∫ θ in Ioo 0 (π/2), w θ * fullProfile S r θ :=
  integral_fold (integrable_fullCharge hb hm r) (fullCharge_reflect hs r)

end UniqueCFT.Entropy.Sweep.Inner
end
