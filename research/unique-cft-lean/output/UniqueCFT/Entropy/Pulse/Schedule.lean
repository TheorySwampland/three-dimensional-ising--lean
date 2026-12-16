module

public import UniqueCFT.Entropy.Pulse.Reflection
public import UniqueCFT.Entropy.Pulse.Inside

/-! The analytic data at fixed speed. The schedule does not assume the
existence of any moving contacts or a lower semicontinuity statement.
Arms are read only at the chosen count of equal pulses in each half. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R L τ k b : ℝ} {c : ℝ → ℝ → ℝ}

/-- Refinement parameters and the cost data for fixed mean speed. -/
structure Schedule (Ω : H) (c : ℝ → ℝ → ℝ) (L b : ℝ) where
  step : ℕ → ℝ
  count : ℕ → ℕ
  cap : ℕ → ℝ
  error : ℕ → ℝ
  multiplier : ℝ
  positive : 0 < multiplier
  small : Tendsto step atTop (𝓝[>] 0)
  many : ∀ᶠ n in atTop, 0 < count n
  length : Tendsto (fun n => count n * step n) atTop (𝓝 L)
  cap_limit : Tendsto cap atTop (𝓝 b)
  negligible : Tendsto (fun n => error n / step n) atTop (𝓝 0)
  table : ∀ n, Path.Table Ω c (step n) (cap n)
  short : ∀ᶠ n in atTop, Path.Short (table n).loss (table n).signed (Sweep.armLimit c)
    (multiplier * step n) (error n)

namespace Schedule

/-- Agreement with the actual two-arm observations in the disk frame. -/
def Reads (p : Schedule Ω c L b) (N : Net H) (R τ k : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ i, ReadsRun (p.table n) N R τ k (p.count n) i

variable {p : Schedule Ω c L b}

theorem Reads.reflect (hr : p.Reads N R τ k) (hJ : Reflection N Ω) (hΩ : ‖Ω‖ = 1) :
    ∀ᶠ n in atTop, Path.arm (p.table n).loss true (p.count n) =
      Path.arm (p.table n).loss false (p.count n) :=
  hr.mono fun _ h => ReadsRun.reflect h hJ hΩ

/-- The extended terminal loss, before proving its finiteness. -/
def terminal (N : Net H) (Ω : H) (R L τ k : ℝ) : ℝ≥0∞ :=
  info N Ω R L (fun a => mean τ k * a) (fun a => mean τ k * a^2)

/-- Discarding finitely many indices requires no pulse measurement
there. The terminal contact supplies the unused values. -/
theorem Reads.moving (hr : p.Reads N R τ k) (v : Vacuum Ω) (hl : Local N.alg)
    (hf : terminal N Ω R L τ k ≠ ⊤) :
    ∃ s : ℕ → Contact Ω (N.alg (disk R)),
      (∀ᶠ n in atTop, (s n).amount = Path.arm (p.table n).loss true (p.count n)) ∧
      (∀ᶠ n in atTop,
        (s n).left = N.alg (pulseArm R (p.count n * p.step n) (p.step n) τ k false) ∧
        (s n).right = N.alg (pulseArm R (p.count n * p.step n) (p.step n) τ k true)) := by
  classical
  let s := fun n => if h : ReadsRun (p.table n) N R τ k (p.count n) true then
    h.moving v hl else contact hl hf
  refine ⟨s, ?_, ?_⟩
  · filter_upwards [hr] with n hn
    rw [show s n = (hn true).moving v hl from dite_eq_left (hn true)]
    exact (hn true).measured v hl
  · filter_upwards [hr] with n hn
    rw [show s n = (hn true).moving v hl from dite_eq_left (hn true)]
    exact ⟨rfl,rfl⟩

theorem Reads.refinement (hr : p.Reads N R τ k) (v : Vacuum Ω) (hl : Local N.alg)
    (hJ : Reflection N Ω) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2)
    (a : ∀ i, CompactTests N (constantArm R L (mean τ k) i))
    (hf : terminal N Ω R L τ k ≠ ⊤) :
    Nonempty (Path.Refinement c (contact hl hf) L b) := by
  obtain ⟨s,hm,he⟩ := hr.moving v hl hf
  exact ⟨⟨p.step, p.count, p.cap, p.error, p.multiplier, p.positive, p.small,
    p.many, p.length, p.cap_limit, p.negligible, p.table, p.short, hr.reflect hJ v.unit,
    s, hm, inside hl hf a hτ hτ' p.small p.length he⟩⟩

end Schedule
end UniqueCFT.Entropy.Pulse
end
