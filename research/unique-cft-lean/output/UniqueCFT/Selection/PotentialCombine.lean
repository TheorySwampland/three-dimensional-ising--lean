module

public import UniqueCFT.Selection.PotentialPartial
public import UniqueCFT.Selection.PotentialDissipation
import UniqueCFT.Selection.PotentialWorkMoment
import Mathlib.Tactic.Choose

/-! The stationary, moving and partial derivative estimates must all
hold on the same tail of each table. Take a maximum only after fixing
the table index. No mesh-independent convergence threshold is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Filter Set Real
open scoped Topology

/-- A measured nonnegative part of the residual retained by the joint
transport inequality. Reference integrability is needed at only one
time per table. -/
structure WorkPart (P : AngularProfile) (W : ℝ → ℝ → ℝ)
    (Z : ℕ → MotionPoint → ℝ) : Prop where
  measurable : ∀ᶠ i in atTop, Measurable (Z i)
  nonneg : ∀ᶠ i in atTop, ∀ᵐ z ∂motionLaw P.a P.b, 0 ≤ Z i z
  finite : ∀ᶠ i in atTop, ∃ t, Integrable (workWeight P.α P.p t (Z i)) (motionLaw P.a P.b)
  part : ∀ᶠ i in atTop, ∀ᶠ t in atTop,
    workAverage P.α P.a P.b P.p t (Z i) ≤ W (P.scale i) t

variable {P : AngularProfile} {S W : ℝ → ℝ → ℝ} {x J : ℝ → ℝ}
  {Z : ℕ → MotionPoint → ℝ} {B D K K' c r r' C ν : ℝ}

theorem WorkPart.all_centers (h : WorkPart P W Z) :
    ∀ᶠ i in atTop, ∀ t, Integrable (workWeight P.α P.p t (Z i)) (motionLaw P.a P.b) := by
  filter_upwards [h.finite, h.measurable] with i hi hm
  obtain ⟨s, hs⟩ := hi
  intro t
  apply (hs.abs.const_mul (exp (P.α * |t - s|))).mono'
  · apply Measurable.aestronglyMeasurable
    have h₁ := workDensity.measurable P.p
    have h₂ := (continuous_timeKernel P.α).measurable
    unfold workWeight
    fun_prop
  · refine Eventually.of_forall fun z => ?_
    have he := timeKernel_translate P.kernel (z.2.2 - s) (t - s)
    rw [show z.2.2 - s - (t - s) = z.2.2 - t by ring] at he
    simp only [Real.norm_eq_abs, workWeight, abs_mul, abs_of_nonneg (timeKernel_nonneg P.kernel _)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (abs_nonneg _)).trans_eq (by ring)

/-- Assemble the time and angle estimates on a common threshold family.
The nonnegative work can be strictly smaller than the full residual W.
The time smoothing of the finite-arm term is shared across all tables. -/
theorem Transport.controls (h : Transport P S x J W B D K c r)
    (hs : PartialTransport P S x J K' r')
    (hl : LateLower (fun ε t => S ε t - x t) P.η C ν)
    (hz : WorkPart P W Z) (hρ : P.ρ = powerDensity P.p) (hp : P.p ≤ 1 / 2)
    (hJ : ∀ t, 0 ≤ J t) (hC : 0 ≤ C) (hν : 0 < ν) (hr : ν ≤ r) :
    ∃ (T : ℕ → ℕ) (A q X Y : ℝ), MovingControl P T A q ∧ WorkControl P T A q c Z ∧
      SliceEnergy P T (fun i t => workAverage P.α P.a P.b P.p t (Z i)) (fun _ => J)
        (fun i => π / 2 * (C * P.scale i ^ ν)) (fun i => K' * P.scale i ^ r') X Y := by
  let A := (π * C + K * B * (1 + D)) * P.η ^ ν
  let q := exp (-(P.v * ν))
  obtain ⟨T₀, hm, hd⟩ := (h.motion hl hC hν hr).threshold hρ
  obtain ⟨X, Y, hX, hY, hb⟩ := h.energy hJ
  have ht : ∀ᶠ i in atTop, ∃ N : ℕ, ∀ t : ℝ, (N : ℝ) ≤ t →
      workAverage P.α P.a P.b P.p t (Z i) ≤ W (P.scale i) t ∧
      ∃ G H : ℝ × ℝ → ℝ, SquareSlope (radiusAverage P.α (P.raw i) t) G H P.a P.b
        (π / 2 * (C * P.scale i ^ ν) + K' * P.scale i ^ r' * (1 + J t)) := by
    filter_upwards [hz.part, hs.slices hl hC hJ] with i hp' hs'
    obtain ⟨a, ha⟩ := eventually_atTop.mp (hp'.and hs')
    obtain ⟨N, hN⟩ := exists_nat_ge a
    exact ⟨N, fun _ ht => ha _ (hN.trans ht)⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp ht
  choose! N hN using hn
  let T (k : ℕ) := max (T₀ k) (N k)
  have h₀ (i : ℕ) : (T₀ i : ℝ) ≤ T i := Nat.cast_le.mpr (le_max_left _ _)
  have h₁ (i : ℕ) : (N i : ℝ) ≤ T i := Nat.cast_le.mpr (le_max_right _ _)
  refine ⟨T, A, q, X, Y, ⟨hm.amplitude, hm.ratio, hm.decay, ?_⟩,
    ⟨hp, h.gain, hz.measurable, hz.nonneg, ?_, ?_⟩,
    ⟨hX, hY, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hm.move.mono fun k hk i hi s ht' => hk i hi s ((h₀ _).trans ht')
  · exact hz.all_centers.mono fun _ hi t _ => hi t
  · filter_upwards [eventually_ge_atTop n] with i hi t ht'
    have he := (hN i hi t ((h₁ i).trans ht')).1
    exact (sub_le_sub (mul_le_mul_of_nonneg_left he h.gain.le) le_rfl).trans
      (hd i i le_rfl t ((h₀ i).trans ht'))
  · exact Eventually.of_forall fun i =>
      mul_nonneg hs.cost (rpow_nonneg (P.admissible i).1.le _)
  · simpa only [mul_zero] using ((scale_power_tendsto_zero P hν).const_mul C).const_mul (π / 2)
  · simpa only [mul_zero] using (scale_power_tendsto_zero P hs.exponent).const_mul K'
  · filter_upwards [eventually_ge_atTop n, hb, hz.nonneg] with i hi hi' hn' t ht'
    have he := (hN i hi t ((h₁ i).trans ht')).1
    exact ⟨workAverage.nonneg P.density.pos (hp.trans_lt (by norm_num)) P.kernel hn' t,
      hJ t, (add_le_add_left he _).trans (hi' t)⟩
  · filter_upwards [eventually_ge_atTop n] with i hi t ht'
    exact (hN i hi t ((h₁ i).trans ht')).2

end UniqueCFT.Selection.FiniteArm
end
