module

public import UniqueCFT.Entropy.Pulse.Schedule
public import UniqueCFT.Entropy.Pulse.Tests
import Mathlib.Tactic.Positivity

/-! Finiteness of the constant-speed contact from the pulse estimates.
First bound each pair of compactly supported matrix tests. Passing to
the two algebra limits in the extended nonnegative reals avoids making
a finiteness assumption at the limiting arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Schedule

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter Sweep
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R L τ k b g : ℝ} {c : ℝ → ℝ → ℝ} {p : Schedule Ω c L b}

theorem Reads.bound (hr : p.Reads N R τ k) (v : Vacuum Ω)
    (hJ : Reflection N Ω) (hd : ArmLaw c g) (hL : 0 < L) {q : ℝ}
    (hq : ∀ᶠ n in atTop, q ≤ Path.arm (p.table n).loss true (p.count n)) :
    q ≤ (armSlope c + b) * (2 * L) := by
  have hs := (tendsto_nhdsWithin_iff.mp p.small).2
  let w : Path.PulseLimit (armLimit c) L b q :=
    ⟨p.step, p.count, fun n => (p.table n).loss, fun n => (p.table n).signed, p.error,
      p.cap, p.multiplier, p.positive, p.small, p.many, p.length, p.cap_limit, p.negligible,
      hs.mono fun n hn => (p.table n).fixed v hd hn, p.short, hr.reflect hJ v.unit,
      fun _ ha => hq.mono fun _ h => ha.trans_le h⟩
  exact (div_le_iff₀ (by positivity : 0 < 2*L)).mp (w.bound hL hd.tendsto_slope)

theorem Reads.test_bound (hr : p.Reads N R τ k) (v : Vacuum Ω) (hl : Local N.alg)
    (hJ : Reflection N Ω) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2)
    (a : ∀ i, CompactTests N (constantArm R L (mean τ k) i))
    (hd : ArmLaw c g) (hL : 0 < L) (i j : ℕ) :
    change Ω ((a true).seq j) (N.alg (disk R)) (join (N.alg (disk R)) ((a false).seq i)) ≤
      ENNReal.ofReal ((armSlope c + b) * (2*L)) := by
  let U := fun n side => pulseArm R (p.count n * p.step n) (p.step n) τ k side
  have hi (side : Bool) (m : ℕ) : ∀ᶠ n in atTop, (a side).seq m ≤ N.alg (U n side) :=
    (a side).eventually_le (fun _ => compact_inside hτ hτ' p.small p.length) m
  apply (ENNReal.ofReal_toReal (by exact ENNReal.ofReal_ne_top)).symm.le.trans
  apply ENNReal.ofReal_mono
  apply hr.bound v hJ hd hL
  filter_upwards [hr, hi false i, hi true j] with n hn h₁ h₂
  exact (((hn true).moving v hl).read_le v.unit h₁ h₂ ((a true).matrices.factor j)).trans_eq
    ((hn true).measured v hl)

/-- The cap correction bounds the complete terminal contact in the
extended reals, even if the arm algebras were initially unbounded. -/
theorem Reads.terminal_bound (hr : p.Reads N R τ k) (v : Vacuum Ω) (hl : Local N.alg)
    (hJ : Reflection N Ω) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2)
    (a : ∀ i, CompactTests N (constantArm R L (mean τ k) i))
    (hd : ArmLaw c g) (hL : 0 < L) :
    terminal N Ω R L τ k ≤ ENNReal.ofReal ((armSlope c + b) * (2*L)) := by
  let D := N.alg (disk R)
  have hs := separate N hl R L (fun x => mean τ k * x) (fun x => mean τ k * x^2)
  have ha := (a false).matrices
  have hb := (a true).matrices
  apply le_of_tendsto (Transfers.tendsto (v.recovery.single hb) hb (le_join_left _ _) hs)
  apply Eventually.of_forall
  intro j
  have hi := (ha.adjoin D Ω).mutual_tendsto v.unit (hb.factor j)
    (hs.symm.mono (hb.subset j) le_rfl)
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hi.sub_const (mutualInfo Ω ((a true).seq j) D)))
  exact Eventually.of_forall fun i => hr.test_bound v hl hJ hτ hτ' a hd hL i j

theorem Reads.finite (hr : p.Reads N R τ k) (v : Vacuum Ω) (hl : Local N.alg)
    (hJ : Reflection N Ω) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2)
    (a : ∀ i, CompactTests N (constantArm R L (mean τ k) i))
    (hd : ArmLaw c g) (hL : 0 < L) : terminal N Ω R L τ k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hr.terminal_bound v hl hJ hτ hτ' a hd hL)

end UniqueCFT.Entropy.Pulse.Schedule
end
