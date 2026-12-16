module

public import UniqueCFT.Entropy.Pressure.Envelope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging a continuous change over a short translation interval

The estimate is uniform in the base point on the entire horizontal
axis. A single mesh therefore works for the whole algebraic comparison.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge MeasureTheory Filter Set
open scoped Topology

def translateProfile (f : Profile) (t x : ℝ) := f (x + t)

theorem Direction.translateRight {f : Profile} (hf : Direction f) (t : ℝ) :
    Direction (translateProfile f t) := by
  obtain ⟨M,hM⟩ := hf.bounded
  exact ⟨fun x => hf.nonneg (x+t), hf.continuous.comp (continuous_id.add continuous_const),
    M, fun x => hM (x+t)⟩

def gridTranslate (δ : ℝ) (m j : ℕ) := (j : ℝ) * (δ / m)

def spread (f : Profile) (δ : ℝ) (m : ℕ) : Profile :=
  ∑ j ∈ Finset.range m, (m : ℝ)⁻¹ • translateProfile f (gridTranslate δ m j)

variable {δ ε : ℝ} {m j : ℕ} {f : Profile}

theorem gridTranslate_mem (hd : 0 < δ) (hj : j ∈ Finset.range m) :
    gridTranslate δ m j ∈ Icc 0 δ := by
  have hj' := Finset.mem_range.mp hj
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj'
  refine ⟨by unfold gridTranslate; positivity, ?_⟩
  calc
    _ ≤ m * (δ / m) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj'.le) (by positivity)
    _ = δ := by field_simp

private theorem lower_sum (hf : Continuous f) (x w : ℝ) (hw : 0 ≤ w)
    (h : ∀ y z : ℝ, y ≤ z → z ≤ y + w → f y - ε ≤ f z) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (x + j*w) - ε) * w) ≤
      ∫ t in x..x+n*w, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a := x + (n:ℝ)*w
    have he : x + (↑(n+1) : ℝ) * w = a+w := by simp [a,add_mul,add_assoc]
    have hm : (f a - ε) * w ≤ ∫ t in a..a+w, f t := by
      have hle := intervalIntegral.integral_mono_on (μ := volume)
        (le_add_of_nonneg_right hw : a ≤ a + w)
        (intervalIntegrable_const (c := f a - ε)) (hf.intervalIntegrable _ _)
        (fun t ht => h a t ht.1 ht.2)
      simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
        mul_comm w] using hle
    rw [Finset.sum_range_succ, he,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable x a) (hf.intervalIntegrable a (a+w))]
    exact add_le_add ih hm

/-- The horizontal average is bounded by the total mass divided by
the available shift length, with arbitrarily small uniform error. -/
theorem spread_le_integral (hf : Direction f) (hc : HasCompactSupport f)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, spread f δ m x ≤ (∫ t, f t) / δ + ε := by
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf.continuous) ε he
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat δ).eventually_lt_const hη] with m hm hw
  intro x
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hbound (y z : ℝ) (hy : y ≤ z) (hz : z ≤ y + δ / m) : f y - ε ≤ f z := by
    have hdist : dist y z < η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy)]
      exact (sub_le_iff_le_add'.mpr hz).trans_lt hw
    have hh := h hdist
    rw [Real.dist_eq] at hh
    linarith only [(abs_lt.mp hh).2]
  have hs := lower_sum hf.continuous x (δ / m) (by positivity) hbound m
  have hw' : (m:ℝ) * (δ / m) = δ := by field_simp
  rw [hw', intervalIntegral.integral_of_le (le_add_of_nonneg_right hd.le)] at hs
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hle := hs.trans (setIntegral_le_integral hi (Eventually.of_forall fun _ => hf.nonneg _))
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hle
  simp only [spread, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, translateProfile,
    gridTranslate, ← Finset.mul_sum]
  rw [← sub_le_iff_le_add, le_div_iff₀ hd]
  refine le_trans (le_of_eq ?_) hle
  have hcalc (u : ℝ) : ((m:ℝ)⁻¹ * u - ε) * δ = (u - m*ε) * (δ / m) := by
    field_simp
  exact hcalc _

end UniqueCFT.Entropy.Pressure
end
