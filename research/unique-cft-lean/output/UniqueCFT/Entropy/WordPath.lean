module

public import UniqueCFT.Entropy.Word
import Mathlib.Tactic.Ring

/-!
# Pulse paths including a straight four-step segment

A pulse occupies one unit. A straight segment occupies four units and is a
single item of the merging table. Replacing an entire period by this item
keeps the exact frame at both ends of every remaining segment.
-/

@[expose] public section
namespace UniqueCFT.Entropy.PulseWord

/-- A positive or negative pulse, or a straight segment of length four. -/
inductive Stroke
  | pulse (i : Bool)
  | flat
  deriving DecidableEq

abbrev Path := List Stroke

namespace Path

structure Frame where
  length : ℕ
  charge : ℤ
  area : ℤ
  deriving DecidableEq

def horizontal (n : ℕ) : Frame := ⟨n, 0, 0⟩

def join (f g : Frame) : Frame :=
  ⟨f.length + g.length, f.charge + g.charge,
    f.area + g.area + 2 * f.charge * g.length⟩

theorem join_assoc (f g k : Frame) : join (join f g) k = join f (join g k) := by
  simp [join, add_assoc]
  ring

@[simp] theorem join_zero (f : Frame) : join (horizontal 0) f = f := by
  simp [join, horizontal]

@[simp] theorem join_horizontal (m n : ℕ) :
    join (horizontal m) (horizontal n) = horizontal (m + n) := by
  simp [join, horizontal]

/-- The spacetime coordinates in the chosen step units. -/
noncomputable def coords (h d : ℝ) (f : Frame) : ℝ × ℝ × ℝ :=
  (f.length * h, f.charge * d, f.area * h * d)

theorem coords_join (h d : ℝ) (f g : Frame) :
    coords h d (join f g) =
      ((coords h d f).1 + (coords h d g).1,
       (coords h d f).2.1 + (coords h d g).2.1,
       (coords h d f).2.2 + (coords h d g).2.2 + 2 * (coords h d f).2.1 * (coords h d g).1) := by
  simp [coords, join, add_mul]
  ring

def step : Stroke → Frame
  | .pulse i => ⟨1, sign i, sign i⟩
  | .flat => horizontal 4

def endpoint : Path → Frame
  | [] => horizontal 0
  | i :: p => join (step i) (endpoint p)

theorem endpoint_append (p q : Path) : endpoint (p ++ q) = join (endpoint p) (endpoint q) := by
  induction p with
  | nil => simp [endpoint]
  | cons i p ih => simp [endpoint, ih, join_assoc]

def Straight (p : Path) : Prop := ∃ n, endpoint p = horizontal n

theorem Straight.append {p q : Path} (hp : Straight p) (hq : Straight q) :
    Straight (p ++ q) := by
  obtain ⟨m, hm⟩ := hp
  obtain ⟨n, hn⟩ := hq
  exact ⟨m+n, by rw [endpoint_append, hm, hn, join_horizontal]⟩

theorem endpoint_wrap {p q : Path} (hpq : endpoint p = endpoint q) (u v : Path) :
    endpoint (u ++ p ++ v) = endpoint (u ++ q ++ v) := by
  simp only [endpoint_append, hpq]

def pulses (w : PulseWord) : Path := w.map Stroke.pulse

theorem pulses_append (u v : PulseWord) : pulses (u ++ v) = pulses u ++ pulses v :=
  List.map_append

theorem endpoint_pulses (w : PulseWord) :
    endpoint (pulses w) = ⟨w.length, charge w, area w⟩ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change join (step (.pulse i)) (endpoint (pulses w)) = _
    rw [ih]
    simp [charge_cons, area, join, step, add_comm]
    ring

theorem straight_pulses {w : PulseWord} (h : Pure w) : Straight (pulses w) :=
  ⟨w.length, by rw [endpoint_pulses, h.1, h.2]; rfl⟩

def flats (n : ℕ) : Path := List.replicate n Stroke.flat

theorem flats_succ (n : ℕ) : flats (n + 1) = [.flat] ++ flats n := by
  simp [flats, List.replicate_succ]

theorem endpoint_flats (n : ℕ) : endpoint (flats n) = horizontal (4 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change join (horizontal 4) (endpoint (flats n)) = _
    rw [ih, join_horizontal, Nat.mul_succ, Nat.add_comm]

theorem straight_flats (n : ℕ) : Straight (flats n) := ⟨_, endpoint_flats n⟩

theorem endpoint_period : endpoint (pulses period) = endpoint [.flat] := by decide

theorem straight_period : Straight (pulses period) :=
  ⟨4, endpoint_period⟩

/-- Replacement in complete paths with horizontal endpoints. The second
path in each context has the same endpoint by `endpoint_wrap`. -/
def Local (J : Path → ℝ) : Prop :=
  ∀ {p q : Path}, endpoint p = endpoint q → ∀ u v u' v' : Path,
    Straight (u ++ p ++ v) → Straight (u' ++ p ++ v') →
    J (u ++ p ++ v) - J (u ++ q ++ v) = J (u' ++ p ++ v') - J (u' ++ q ++ v')

variable {J : Path → ℝ}

theorem Local.locality (h : Local J) : Locality (J ∘ pulses) := by
  intro p q hpq u v u' v' hp _ hp' _
  have he : endpoint (pulses p) = endpoint (pulses q) := by
    rw [endpoint_pulses, endpoint_pulses, hpq.length, hpq.charge, hpq.area]
  have hu := straight_pulses hp
  have hu' := straight_pulses hp'
  simp only [pulses_append] at hu hu'
  simpa only [Function.comp_apply, pulses_append] using h he _ _ _ _ hu hu'

/-- Each period can be replaced while keeping all the other readings. -/
theorem Local.replace (h : Local J) (m n : ℕ) :
    J (pulses (periods m) ++ flats n) =
      J (flats (m + n)) + m * (J (pulses period) - J [.flat]) := by
  induction m generalizing n with
  | zero => simp [pulses, periods]
  | succ m ih =>
    have hs := ((straight_pulses (pure_periods m)).append straight_period).append (straight_flats n)
    have e := h endpoint_period (pulses (periods m)) (flats n) [] [] hs
      (by simpa using straight_period)
    have he : periods (m + 1) = periods m ++ period := periods_add m 1
    rw [he, pulses_append]
    simp only [List.nil_append, List.append_nil, List.append_assoc, ← flats_succ] at e ⊢
    rw [sub_eq_iff_eq_add.mp e, ih, Nat.succ_add, Nat.add_succ, Nat.cast_succ]
    ring

/-- The two uses of locality, for opposite swaps and for straight
replacement, are both discharged by the same hypothesis. -/
theorem Local.longBlock (h : Local J) (g : Growth (J ∘ pulses)) (m : ℕ) :
    J (pulses (PulseWord.longBlock m)) =
      J (flats m) + m * (J (pulses period) - J [.flat]) := by
  have e := Locality.block_eq_periods h.locality g m
  rw [Function.comp_apply, Function.comp_apply] at e
  rw [e]
  simpa [flats] using h.replace m 0

end Path
end UniqueCFT.Entropy.PulseWord
