module

public import UniqueCFT.Entropy.Loop.Anchor.Cap
public import UniqueCFT.Entropy.Loop.Anchor.Tip
public import UniqueCFT.Entropy.Repair.CapCost
public import UniqueCFT.Entropy.Loop.ForceObservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pressure comparison at every angle of the retained common arc.
All sector orientations have the same majorant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Geometry Shoulder ArcLoop

variable {g : Bend} {r R β N ψ φ : ℝ} {S : Finset Site → ℝ} {M : ℝ}

theorem local_read (g : Bend) (S : Finset Site → ℝ) (r : ℝ) (K : Set ℂ) (z : ℂ) :
    TwoSided.pressure S K (g.localAt r z) =
      TwoSided.pressure S (g.localAt r ⁻¹' K) z :=
  TwoSided.pressure_motion S (Circle.exp (- -g.α)) (g.base r) (fun _ => Iff.rfl) z

theorem Opening.compare (h : g.Opening β) (hs : Submodular S) (hm : SiteBound S M)
    (hr : 0 < r) (he : g.T = N*R+N*r) (hi : N*r ∈ g.interval)
    (hψ : ψ ∈ Icc (π/4) (π/2)) (hφ : φ ∈ Ioo 0 (β/2)) :
    |Repair.readAt S (Repair.upperSide N R r ψ) (N*r) β φ -
      Repair.readAt S (joint (N*r) β (N*R) β) (N*r) β φ| ≤ g.price S (g.tip (N*r) φ) := by
  have hh := (h.cap hr he hi hψ).compare (h.reference hi) hs hm hi
    (h.tip_active hi hφ) (h.tip_clock hi hφ)
  rw [Bend.cap,Bend.reference,←local_read,←local_read,h.tip_local (g.positive hi) hφ,
    show g.T - N*r = N*R by rw [he,add_sub_cancel_right]] at hh
  exact hh

theorem measurable_price (g : Bend) (S : Finset Site → ℝ) : Measurable (g.price S) :=
  Order.measurable_loss _ S g.window_active g.window_plate g.window_upper

theorem price_bound (g : Bend) (hm : SiteBound S M) (z : ℂ) : |g.price S z| ≤ M+M :=
  (abs_add_le _ _).trans (add_le_add (TwoSided.pressure_bound hm _ _)
    (TwoSided.pressure_bound hm _ _))

theorem tip_integrable (g : Bend) (hm : SiteBound S M) (r β : ℝ) :
    IntegrableOn (fun φ => g.price S (g.tip r φ)) (Ioo 0 (β/2)) := by
  have hc : Continuous (g.tip r) :=
    g.continuous_tip.comp (continuous_const.prodMk continuous_id)
  exact Integrable.of_bound ((g.measurable_price S).comp hc.measurable).aestronglyMeasurable (M+M)
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact g.price_bound hm _)

theorem Opening.mismatch (h : g.Opening β) (hs : Submodular S) (hm : SiteBound S M)
    (hr : 0 < r) (he : g.T = N*R+N*r) (hi : N*r ∈ g.interval)
    (hψ : ψ ∈ Icc (π/4) (π/2)) :
    Repair.mismatch S (Repair.upperSide N R r ψ) (joint (N*r) β (N*R) β) N r β ≤
      N^2*r * ∫ φ in Ioo 0 (β/2), g.price S (g.tip (N*r) φ) := by
  have ha := ((Repair.integrable_readAt hm (Repair.measurable_upperSide N R r ψ) (N*r) β).sub
    (Repair.integrable_readAt hm (joint_measurableSet (N*r) β (N*R) β) (N*r) β)).abs
  rw [Repair.mismatch]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg N) hr.le)
  rw [integral_Ioc_eq_integral_Ioo]
  apply integral_mono_ae (ha.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)) (g.tip_integrable hm _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  exact h.compare hs hm hr he hi hψ hφ

private theorem sector {ψ : ℝ} (hψ : ψ ∈ Icc (3*angleWidth) (4*angleWidth)) :
    ψ ∈ Icc (π/4) (π/2) := by
  unfold angleWidth at hψ
  exact ⟨by linarith only [hψ.1,pi_pos],by linarith only [hψ.2]⟩

private theorem constant_average (a : ℝ) : angleAverage (fun _ => a) = a := by
  rw [angleAverage,intervalIntegral.integral_const,smul_eq_mul]
  have hn := angleWidth_pos.ne'
  field_simp
  ring

theorem Opening.anchor (h : g.Opening β) (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hd : ExteriorDecay S) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (he : g.T = N*R+N*r) (hi : N*r ∈ g.interval) :
    anchorCost S N R r β ≤
      (R+r) * (β/2 * (N^2*r * ∫ φ in Ioo 0 (β/2), g.price S (g.tip (N*r) φ))) := by
  have hp := Fillet.axis_angle_pi h.range
  have hc : Repair.CapSide S N R r β (Repair.upperSide N R r) id :=
    fun _ hψ _ hφ => Repair.upper_side hs hf hd hn hr hg
      ⟨(by linarith only [pi_pos] : (0:ℝ) ≤ π/4).trans (sector hψ).1,(sector hψ).2⟩ hp hφ
  have hu := hc.bound hs.site h.positive.le hr.le (joint_measurableSet (N*r) β (N*R) β)
    measurable_id (Repair.measurable_upperSide _ _ _)
  rw [Repair.reading_joint _ _ _ _ h.positive.le] at hu
  have ht : IntervalIntegrable (fun ψ => ∫ φ in Ioc (0 : ℝ) (β/2), capSample S N R r id ψ φ)
      volume (3*angleWidth) (4*angleWidth) := by
    have ht := (Repair.loop hs hn hr hg h.positive.le hp.le (force S) 0).int_upper
    simp_rw [← intervalIntegral.integral_of_le (half_pos h.positive).le]
    exact ht
  rw [angleAverage_sub_const _ _ ht] at hu
  have hu' := hc.integrable hs.site h.positive.le
    (joint_measurableSet (N*r) β (N*R) β) measurable_id
  let c := N^2*r * ∫ φ in Ioo 0 (β/2), g.price S (g.tip (N*r) φ)
  have hl := intervalIntegral.integral_mono_on
    (show 3*angleWidth ≤ 4*angleWidth by linarith only [angleWidth_pos])
    hu' (intervalIntegrable_const (c := c))
    (fun ψ hψ => h.mismatch hs.submod hs.site hr he hi (sector hψ))
  have H := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr angleWidth_pos.le)
  change angleAverage _ ≤ angleAverage (fun _ => c) at H
  rw [constant_average] at H
  exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left H (half_pos h.positive).le))
    (by linarith only [hr,hg] : 0 ≤ R+r)

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
