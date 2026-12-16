module

public import UniqueCFT.Selection.PotentialProfile
import Mathlib.Tactic.Linarith

/-! Selection estimates from the one-dimensional aperture motion. The
motion can be controlled by finite increments or by an almost everywhere
lower bound on absolutely continuous paths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- The unit-step schedule needs one time unit per aperture step plus
two units for testing near the center. -/
def motionWindow (k : ℕ) : ℕ := k + 2

/-- A geometric bound for losses on each unit of angular motion.
A terminal index k may have its own time threshold. -/
structure MovingControl (P : AngularProfile) (T : ℕ → ℕ) (A q : ℝ) : Prop where
  amplitude : 0 ≤ A
  ratio : 0 ≤ q
  decay : q < 1
  move : ∀ᶠ k in atTop, ∀ i ≤ k, ∀ s : ℝ, (T k : ℝ) ≤ s →
    ∀ u ∈ Ioc (0 : ℝ) 1, P.table i s ≤ P.path i s u + (A * q ^ i) * u

namespace MovingControl

variable {P : AngularProfile} {T : ℕ → ℕ} {A q : ℝ}

/-- The path estimate follows from the single signed directional
derivative lower bound. Absolute continuity is required only along the
path, not in the two time-aperture coordinates jointly. -/
theorem of_slices (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ᶠ k in atTop, ∀ i ≤ k, ∀ s : ℝ, (T k : ℝ) ≤ s →
      ∃ g : ℝ → ℝ, SliceSlope (P.path i s) g 0 1 (A * q ^ i)) :
    MovingControl P T A q := by
  refine ⟨hA, hq, hq', ?_⟩
  filter_upwards [h] with k hk
  intro i hi s hs u hu
  obtain ⟨g, hg⟩ := hk i hi s hs
  simpa only [P.path_zero, sub_zero] using hg.loss zero_lt_one le_rfl hu.2 hu.1.le

/-- Classical directional estimates also suffice without forming an
absolutely continuous representative explicitly. -/
theorem of_derivative (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ᶠ k in atTop, ∀ i ≤ k, ∀ s : ℝ, (T k : ℝ) ≤ s →
      ContinuousOn (P.path i s) (Icc 0 1) ∧ ∀ u ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (P.path i s) u ∧ -(A * q ^ i) ≤ deriv (P.path i s) u) :
    MovingControl P T A q := by
  refine ⟨hA, hq, hq', ?_⟩
  filter_upwards [h] with k hk
  intro i hi s hs u hu
  obtain ⟨hc, hd⟩ := hk i hi s hs
  have hsub : Ioo 0 u ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hu.2
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope (P.path i s) hu.1
    (hc.mono (Icc_subset_Icc le_rfl hu.2))
    (fun y hy => (hd y (hsub hy)).1.differentiableWithinAt)
  rw [P.path_zero, sub_zero] at he
  have hstep := (le_div_iff₀ hu.1).mp ((hd x (hsub hx)).2.trans_eq he)
  linarith only [hstep]

theorem slope (h : MovingControl P T A q) :
    ∀ᶠ k in atTop, SlopeControl (P.table k) (T k) (A * q ^ k) := by
  filter_upwards [h.move] with k hk
  exact ⟨fun t _ => P.differentiable k t,
    fun t ht => P.fixed_lower k t (hk k le_rfl t ht)⟩

/-- A fixed coarse aperture has a lower bound on some late tail, even
if its own index precedes the threshold for the motion estimates. -/
theorem slope_at (h : MovingControl P T A q) (i : ℕ) :
    ∃ N : ℕ, SlopeControl (P.table i) N (A * q ^ i) := by
  obtain ⟨k, hk, hik⟩ := (h.move.and (eventually_ge_atTop i)).exists
  exact ⟨T k, fun t _ => P.differentiable i t,
    fun t ht => P.fixed_lower i t (hk i hik t ht)⟩

theorem potential (h : MovingControl P T A q) :
    PotentialControl P.table T motionWindow (fun k => A * q ^ k) := by
  refine potential_control_of_geometric (B := 2) h.ratio h.decay h.amplitude ?_ ?_ h.slope
  · exact Eventually.of_forall fun k => Nat.zero_lt_succ _
  · refine Eventually.of_forall fun k => ?_
    unfold motionWindow
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k]

theorem aperture (h : MovingControl P T A q) :
    ApertureControl P.table T motionWindow (fun k => (k : ℝ))
      (fun i => A / (1 - q) * q ^ i) := by
  have hq := sub_pos.mpr h.decay
  refine ⟨fun _ _ hk => Nat.cast_le.mpr hk, ?_, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun k => by simp [motionWindow]
  · exact fun i => mul_nonneg (div_nonneg h.amplitude hq.le) (pow_nonneg h.ratio _)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h.ratio h.decay).const_mul (A / (1 - q))
  · exact Eventually.of_forall fun _ i _ t _ => P.order i (i + 1) (Nat.le_succ i) t
  · filter_upwards [h.move] with k hk
    intro i hi s hs
    have he : A / (1 - q) * q ^ i - A / (1 - q) * q ^ (i + 1) = A * q ^ i := by
      calc
        _ = A / (1 - q) * (1 - q) * q ^ i := by rw [pow_succ]; ring
        _ = _ := by rw [div_mul_cancel₀ _ hq.ne']
    rw [he]
    simpa only [P.path_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] using
      hk i hi.le s hs 1 ⟨zero_lt_one, le_rfl⟩

/-- Only one fixed aperture needs the average upper comparison. Its
polynomial growth and the bounds at all finer apertures are automatic. -/
theorem cofinal (h : MovingControl P T A q) {i : ℕ} {a B C D H : ℝ} {Y : ℝ → ℝ}
    (hC : 0 < C)
    (hy : ∀ᶠ n : ℕ in atTop, IntervalIntegrable Y volume a n)
    (havg : ∀ᶠ n : ℕ in atTop, (∫ t in a..(n : ℝ), Y t) ≤ H + D * n)
    (hupper : ∀ᶠ t : ℝ in atTop, P.table i t ≤ C * (B + Y t + deriv (P.table i) t)) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  obtain ⟨N, hs⟩ := h.slope_at i
  exact h.aperture.cofinal_bounds (hs.cofinal_of_integral
    (mul_nonneg h.amplitude (pow_nonneg h.ratio _)) hC (P.polynomial i) hy havg hupper)

end MovingControl
end UniqueCFT.Selection
end
