module

public import UniqueCFT.Entropy.Repair.Frame

/-! Exact physical weights in a local change of conditioning region.
After rotating and reflecting to the common shoulder, the bulk disk
term cancels. Only the absolute pressure difference on the shared
angular segment remains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Sweep Set MeasureTheory Filter Real

def readAt (S : Finset Site → ℝ) (A : Set ℂ) (s β φ : ℝ) :=
  TwoSided.pressure S A (-Shoulder.point s β (Shoulder.rise s φ))

def reading (S : Finset Site → ℝ) (A : Set ℂ) (N s β : ℝ) (k : ℝ → ℝ) :=
  N^2 * s * ∫ φ in Ioc (0 : ℝ) (β/2), k φ * (rootMean S (N*s) - readAt S A (N*s) β φ)

def mismatch (S : Finset Site → ℝ) (A B : Set ℂ) (N s β : ℝ) :=
  N^2 * s * ∫ φ in Ioc (0 : ℝ) (β/2), |readAt S A (N*s) β φ - readAt S B (N*s) β φ|

variable {S : Finset Site → ℝ} {A B : Set ℂ} {M N s β K : ℝ}

theorem integrable_readAt (hm : SiteBound S M) (ha : MeasurableSet A) (s β : ℝ) :
    IntegrableOn (readAt S A s β) (Ioc 0 (β/2)) := by
  have he : Continuous (Shoulder.rise s) := by unfold Shoulder.rise; fun_prop
  have hz : Measurable (fun t => -Shoulder.point s β (Shoulder.rise s t)) :=
    (Shoulder.measurable_point measurable_const measurable_const he.measurable).neg
  have hu : Measurable (readAt S A s β) :=
    TwoSided.measurable_pressure S (K := fun _ : ℝ => A) (measurable_snd ha) hz
  exact Integrable.of_bound hu.aestronglyMeasurable M (Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs, readAt]; exact TwoSided.pressure_bound hm _ _)

theorem integrable_reading (hm : SiteBound S M) (ha : MeasurableSet A) (s β : ℝ)
    {k : ℝ → ℝ} (hk : Measurable k) (hw : ∀ t, |k t| ≤ 1) :
    IntegrableOn (fun φ => k φ * (rootMean S s - readAt S A s β φ)) (Ioc 0 (β/2)) := by
  have hi := (integrable_const (rootMean S s) (μ := volume.restrict (Ioc 0 (β/2)))).sub
    (integrable_readAt hm ha s β)
  apply hi.mono (hk.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with t
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw t)

theorem mismatch_bound (hm : SiteBound S M) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (N : ℝ) (hs : 0 ≤ s) {k : ℝ → ℝ} (hk : Measurable k) (hw : ∀ t, |k t| ≤ 1)
    (hK : ∀ t ∈ Ioc (0 : ℝ) (β/2), |k t| ≤ K) :
    |reading S A N s β k - reading S B N s β k| ≤ K * mismatch S A B N s β := by
  have hi := ((integrable_readAt hm ha (N*s) β).sub (integrable_readAt hm hb (N*s) β)).abs
  rw [reading, reading, mismatch, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hs),
    mul_left_comm K, ← integral_sub (integrable_reading hm ha _ _ hk hw)
      (integrable_reading hm hb _ _ hk hw), ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hs)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul K)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Real.norm_eq_abs, Pi.sub_apply, ← mul_sub,
    sub_sub_sub_cancel_left, abs_mul]
  rw [abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hK _ ht) (abs_nonneg _)

theorem reading_side (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (g : CapGraph) (p : Plane) (θ : ℝ)
    (hn : 0 < N) (hs : s ≠ 0) {δ : ℝ} (hd : δ = -1 ∨ δ = 1)
    (hb : 0 ≤ β) (hp : β < π) (k : ℝ → ℝ) :
    (∫ φ in Ioc (0 : ℝ) (β/2), k φ * ((field h.site g N).wing p θ s δ β).density φ) =
      reading S (localSide g.body N p θ s δ) N |s| β k := by
  rw [reading, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro φ hφ
  have ht : φ ∈ Icc (0 : ℝ) β := ⟨hφ.1.le, hφ.2.trans (half_le_self hb)⟩
  simp only [RepairField.wing, deficit_eq h.submod h.site he, readAt]
  rw [← frame_point p θ hn hs hd hp ht, pressure_frame hf _ _ _ _ hs hd]
  ring

theorem reading_joint (S : Finset Site → ℝ) (N s u : ℝ) (hb : 0 ≤ β) (k : ℝ → ℝ) :
    reading S (Shoulder.joint (N*s) β (N*u) β) N s β k = Shoulder.moment S N s u β k := by
  rw [Shoulder.moment, intervalIntegral.integral_of_le (div_nonneg hb two_pos.le)]
  rfl

end UniqueCFT.Entropy.Repair
end
