module

public import UniqueCFT.Entropy.WordMerge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite net loss and the long-path bound

For a fixed pulse geometry the cost per unit length is bounded by the
straight-arm rate, the cost of one period and the signed cap correction.
Using lengths divisible by twice the target arm length retains all arms.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Path

open Filter

variable {d : Path → Path → ℝ} {I : Path → ℝ} {h : ℝ} {F : ℝ → ℝ}

/-- Straight cuts are the second differences of the single-arm excess.
Straight paths have zero signed cap correction. -/
structure FlatRule (d : Path → Path → ℝ) (I : Path → ℝ) (h : ℝ) (F : ℝ → ℝ) : Prop where
  cap : ∀ m, I (flats m) = 0
  cut : ∀ m : ℕ, d [.flat] (flats m) =
    F (4*h) + F (4*m*h) - F (4*(m+1 : ℝ)*h)
  nonneg : ∀ m : ℕ, 0 ≤ F (4*m*h)

theorem FlatRule.cost_flats (hr : FlatRule d I h F) (hd : MergeLaw d) (m : ℕ) :
    cost d (flats m) = m * F (4*h) - F (4*m*h) := by
  induction m with
  | zero =>
    have e := hr.cut 0
    simp [hd.nil_right, flats] at e
    simp [cost, flats, ← e]
  | succ m ih =>
    rw [flats_succ, hd.cost_append, hd.cost_singleton, hr.cut, ih, Nat.cast_succ]
    ring

/-- Exact identity before dropping the nonnegative long straight-arm term. -/
theorem FlatRule.balance (hr : FlatRule d I h F) (hd : MergeLaw d)
    (hl : Local (net d I)) (hg : Growth (net d I ∘ pulses)) (m : ℕ) :
    cost d (pulses (longBlock m)) + F (4*m*h) =
      m * (F (4*h) + net d I (pulses period)) + I (pulses (longBlock m)) := by
  have e := hl.longBlock hg m
  have hflat : I [.flat] = 0 := hr.cap 1
  unfold net at e ⊢
  rw [hr.cap, hr.cost_flats hd, hd.cost_singleton, hflat] at e
  linarith only [e]

/-- The cost bound on one finite table, before taking any limit. -/
theorem FlatRule.upper (hr : FlatRule d I h F) (hd : MergeLaw d)
    (hl : Local (net d I)) (hg : Growth (net d I ∘ pulses))
    (hh : 0 < h) (m : ℕ) (hm : 0 < m) :
    cost d (pulses (longBlock m)) / (4*m*h) ≤
      F (4*h) / (4*h) + net d I (pulses period) / (4*h) +
      I (pulses (longBlock m)) / (4*m*h) := by
  have h₁ := hr.balance hd hl hg m
  have h₂ := hr.nonneg m
  field_simp
  linarith only [h₁, h₂]

/-- The lower bound holds on every exact packing.
The two signs enter with equal weights. -/
theorem lower (hd : MergeLaw d) (hh : 0 < h) (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (arm d true m + arm d false m) / (4*m*h) ≤
      cost d (pulses (longBlock (2*m*k))) / (4 * ((2*m*k : ℕ) : ℝ) * h) := by
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  linarith only [pack_longBlock hd m k]

/-- An eventual upper estimate on the cap cost per unit length. -/
def CapUpper (I : Path → ℝ) (h b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    I (pulses (longBlock m)) / (4*m*h) ≤ b + ε

/-- Pass to the long-path limit at fixed pulse geometry and fixed arm
length. No continuity in either parameter is used here. -/
theorem FlatRule.pair_le (hr : FlatRule d I h F) (hd : MergeLaw d)
    (hl : Local (net d I)) (hg : Growth (net d I ∘ pulses))
    (hh : 0 < h) {b : ℝ} (hc : CapUpper I h b) (m : ℕ) (hm : 0 < m) :
    (arm d true m + arm d false m) / (4*m*h) ≤
      F (4*h) / (4*h) + net d I (pulses period) / (4*h) + b := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc ε hε)
  let k := N + 1
  have hk : 0 < k := Nat.succ_pos N
  have hp : 0 < 2*m*k := by positivity
  have hn : N ≤ 2*m*k := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left k (by positivity))
  refine (lower hd hh m k hm hk).trans ((hr.upper hd hl hg hh _ hp).trans ?_)
  rw [add_assoc _ b ε]
  exact add_le_add le_rfl (hN _ hn)

theorem FlatRule.arm_le (hr : FlatRule d I h F) (hd : MergeLaw d)
    (hl : Local (net d I)) (hg : Growth (net d I ∘ pulses))
    (hh : 0 < h) {b : ℝ} (hc : CapUpper I h b) (m : ℕ) (hm : 0 < m)
    (hs : arm d true m = arm d false m) :
    arm d true m / (2*m*h) ≤
      F (4*h) / (4*h) + net d I (pulses period) / (4*h) + b := by
  refine le_trans (le_of_eq ?_) (hr.pair_le hd hl hg hh hc m hm)
  rw [← hs]
  field_simp
  ring

/-- The period has exactly three internal cuts. -/
theorem net_period_le (hd : MergeLaw d) {a b : ℝ}
    (ha : ∀ (i : Stroke) (p : Path), p.length < 4 → d [i] p ≤ a)
    (hb : |I (pulses period)| ≤ b) : net d I (pulses period) ≤ 3 * a + b := by
  let x := Stroke.pulse true
  let y := Stroke.pulse false
  have e : cost d (pulses period) =
      ((cost d [x] + d [y] [x]) + d [y] [y,x]) + d [x] [y,y,x] := by rfl
  rw [net, e, hd.cost_singleton]
  linarith only [ha x [y,y,x] (by decide), ha y [y,x] (by decide),
    ha y [x] (by decide), (abs_le.mp hb).1]

end UniqueCFT.Entropy.PulseWord.Path
end
