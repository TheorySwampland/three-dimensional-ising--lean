module

public import UniqueCFT.Conformal.Modular.Table.Tile.Layout
public import UniqueCFT.Entropy.Pulse.RailSchedule
public import UniqueCFT.Conformal.Pressure.Many

/-! Compare the simultaneous rise in an actual rail schedule with
the signed cap difference and the measured merge at the end of the
first run. Both exterior equalities concern the original word only. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Entropy.Pulse Entropy.PulseWord Entropy.PulseWord.Algebra
open Entropy.Pressure
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {R h τ k : ℝ}
    {m : ℕ} {t : Finset ℕ} {f : Profile} {s : Speed R h τ k}

/-- The two unmodified static components of the testing algebra. -/
def fixed (N : Net H) (s : Speed R h τ k) (m : ℕ) :=
  join (N.alg (s.rails (long_straight m)).lower) (N.alg (tails (2*R) (duration h (long m))))

def probe (N : Net H) (s : Speed R h τ k) (m : ℕ) :=
  join (fixed N s m) (N.alg (onward R h τ k (first m) (tail m)))

abbrev Read (N : Net H) (Ω : H) (s : Speed R h τ k) (m : ℕ) : Prop :=
  Cut Ω (oppositeCut N (background s m)) (fixed N s m) (wholeTube N R h τ k (first m))
    (N.alg (finish R h τ k (first m))) (N.alg (onward R h τ k (first m) (tail m)))

variable (r : RailSchedule N Ω R) (v : Vacuum Ω)

include r v in
theorem read {u : Frames N Ω h τ k} (V : RailMotion N Ω R) (d : DiskSeam u R)
    (he : (wholeTube N R h τ k (long m)).commutant = exterior N (s.rails (long_straight m)))
    (hf : full N Ω R h τ k (first m) (tail m) ≠ ⊤) : Read N Ω s m := by
  let a := (r.scale v s).family (duration h (long m))
  let i := s.guardedPair (long_straight m)
  exact cut_of_seam V d v hf
    (v.recovery.join_approximable (a.lower_test i) a.cap_test (a.lower_cap i)) he

namespace Layout

variable (l : Layout s f m t)
include l

def signed (l : Layout s f m t) :=
  ((r.scale v s).family (duration h (long m))).signed
    ((r.scale v s).reference (duration_nonneg s.step.le (long m))) l.pair

def fee (N : Net H) (Ω : H) (l : Layout s f m t) :=
  chargeAt Ω (oppositeCut N (background s m)) (oppositeCut N l.rails.g) (probe N s m)

omit [TopologicalSpace.SeparableSpace H] in
include r in
theorem arm_apart :
    Apart (oppositeCut N l.rails.g) (N.alg (onward R h τ k (first m) (tail m))) :=
  (r.local_net.opposite_le _).trans (anti (N.mono l.arm))

omit [TopologicalSpace.SeparableSpace H] in
include r in
theorem disk_apart :
    Apart (oppositeCut N l.rails.g) (N.alg (finish R h τ k (first m))) :=
  (r.local_net.opposite_le _).trans (anti (N.mono l.disk))

include r v in
theorem fixed_apart : Apart (oppositeCut N l.rails.g) (fixed N s m) := by
  let a := (r.scale v s).family (duration h (long m))
  exact (a.apart l.pair).join_right (a.upper_cap l.pair)

include r v in
theorem probe_apart : Apart (oppositeCut N l.rails.g) (probe N s m) :=
  (l.fixed_apart r v).join_right (l.arm_apart r)

include r v in
theorem finite (hr : Read N Ω s m) : l.fee N Ω ≠ ⊤ := by
  let a := (r.scale v s).family (duration h (long m))
  have hf := upper_finite a (i := s.guardedPair (long_straight m)) (j := l.pair) l.grows
  have hp : oppositeCut N (background s m) ≤ oppositeCut N l.rails.g :=
    oppositeCut_mono N (le_add_of_nonneg_right l.change.nonneg)
  exact Cut.expense_finite hr v hp (l.fixed_apart r v) (l.arm_apart r) (l.disk_apart r) hf

theorem bound {u : Frames N Ω h τ k} (V : RailMotion N Ω R)
    (d : DiskSeam u R) (hr : Read N Ω s m) :
    (l.fee N Ω).toReal ≤ l.signed r v - (r.scale v s).signed (long m) +
      (full N Ω R h τ k (first m) (tail m)).toReal := by
  rw [← charge_finish V d v, Normalization.signed, dite_eq_left (long_straight m)]
  let a := (r.scale v s).family (duration h (long m))
  exact expense_signed a (i := s.guardedPair (long_straight m)) (j := l.pair)
    (A := wholeTube N R h τ k (first m)) (D := N.alg (finish R h τ k (first m)))
    (Y := N.alg (onward R h τ k (first m) (tail m))) v hr
    ((r.scale v s).reference (duration_nonneg s.step.le (long m))) l.grows rfl
    (l.arm_apart r) (l.disk_apart r)

end Layout

end UniqueCFT.Modular.Table.Tile
end
