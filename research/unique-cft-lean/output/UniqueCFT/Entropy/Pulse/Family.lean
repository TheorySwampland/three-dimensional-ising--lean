module

public import UniqueCFT.Entropy.Pulse.Table
public import UniqueCFT.Entropy.Pulse.Refinement

/-! The physical conditions for one sequence of speeds. A table is
required only at sufficiently small steps. Neither a limiting contact
nor a choice of integer run lengths is part of these conditions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Sweep Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R L τ k b g z : ℝ}

/-- Data at one speed. The same family works at any fixed arm length. -/
structure Family (N : Net H) (Ω : H) (R τ k b : ℝ) where
  lower : 0 < τ
  upper : τ < 1/4
  multiplier : ℝ
  positive : 0 < multiplier
  step : ℕ → ℝ
  cap : ℕ → ℝ
  error : ℕ → ℝ
  small : Tendsto step atTop (𝓝[>] 0)
  cap_limit : Tendsto cap atTop (𝓝 b)
  negligible : Tendsto (fun n => error n / step n) atTop (𝓝 0)
  cuts : ∀ᶠ n in atTop, (spatialGain Ω).cut.Realizes (full N Ω R (step n) τ k)
  costs : ∀ᶠ n in atTop, ∃ d : Costs N Ω R (step n) τ k (cap n),
    Path.Short (fun p q => (full N Ω R (step n) τ k p q).toReal) d.signed
      (armLimit (netContact Ω (planeNet N) R)) (multiplier * step n) (error n)

theorem Family.schedule (f : Family N Ω R τ k b) (hL : 0 < L) :
    ∃ p : Schedule Ω (netContact Ω (planeNet N) R) L b, p.Reads N R τ k := by
  apply schedule_of_tables hL f.positive f.small f.cap_limit f.negligible
  filter_upwards [f.cuts, f.costs, (tendsto_nhdsWithin_iff.mp f.small).2] with n hc he hh
  obtain ⟨d,hd⟩ := he
  exact ⟨d.table hh hc, hd, fun m _ => d.readsRun hh hc f.lower f.upper m⟩

variable [TopologicalSpace.SeparableSpace H]

/-- The row on the original time-zero disk. The two losses on the
right of the cut are retained in the physical normalization. -/
theorem pulseRow_of_families (v : Vacuum Ω) (hl : Local N.alg) (hJ : Reflection N Ω)
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U))
    (hd : ArmLaw (netContact Ω (planeNet N) R) g) (hL : 0 < L)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, ∃ τ k, Nonempty (Family N Ω R τ k (-z + e n))) :
    Nonempty (PulseRow Ω (planeNet N (diskAt R 0)) (netContact Ω (planeNet N) R) z) := by
  rw [diskAt_zero, planeNet_disk]
  apply pulseRow_of_eventually v hl hJ hm hd hL he
  filter_upwards [hr] with n hn
  obtain ⟨τ,k,⟨f⟩⟩ := hn
  exact ⟨τ,k,f.lower.le, f.upper.le.trans (by norm_num), f.schedule hL⟩

/-- The disk rate comparison applies to every fixed positive length.
Here the terminal charges are those of the constant-speed regions,
with no abstract choice of contacts. -/
theorem vanishing_of_families (v : Vacuum Ω) (hl : Local N.alg) (hJ : Reflection N Ω)
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U))
    (hd : ArmLaw (netContact Ω (planeNet N) R) g) (hL : 0 < L)
    {e s speed : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, Nonempty (Family N Ω R (s n) (speed n) (-z + e n)))
    (hz : armSlope (netContact Ω (planeNet N) R) = z) :
    Tendsto (fun n => (Schedule.terminal N Ω R L (s n) (speed n)).toReal) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    ?_ (show Tendsto (fun n => e n * (2*L)) atTop (𝓝 0) by simpa using he.mul_const (2*L))
  filter_upwards [hr] with n hn
  obtain ⟨f⟩ := hn
  obtain ⟨p,hp⟩ := f.schedule hL
  have ha := constantTests hm R L (mean (s n) (speed n))
  have ht := hp.terminal_bound v hl hJ f.lower.le (f.upper.le.trans (by norm_num)) ha hd hL
  rw [hz, ← add_assoc, add_neg_cancel, zero_add] at ht
  have hu := hp.bound v hJ hd hL (q := 0) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  rw [hz, ← add_assoc, add_neg_cancel, zero_add] at hu
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hu)

end UniqueCFT.Entropy.Pulse
end
