module

public import UniqueCFT.Entropy.WordPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Merging losses for a finite table

A cut is charged its conditional information. The two-cut identity
suffices for independence of the binary merge order. All entries here
are finite, so the argument never subtracts divergent entropies.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord

variable {α : Type*} {d : List α → List α → ℝ}

/-- The nonnegative loss at a cut satisfies the two-cut chain identity. -/
structure MergeLaw (d : List α → List α → ℝ) : Prop where
  nil_left : ∀ p, d [] p = 0
  nil_right : ∀ p, d p [] = 0
  nonneg : ∀ p q, 0 ≤ d p q
  chain : ∀ p q r, d p (q ++ r) + d q r = d p q + d (p ++ q) r

/-- Merge from the right, one entry at a time. -/
def cost (d : List α → List α → ℝ) : List α → ℝ
  | [] => 0
  | i :: p => cost d p + d [i] p

theorem MergeLaw.cost_singleton (h : MergeLaw d) (i : α) : cost d [i] = 0 := by
  simp [cost, h.nil_right]

theorem MergeLaw.cost_nonneg (h : MergeLaw d) (w : List α) : 0 ≤ cost d w := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => exact add_nonneg ih (h.nonneg [i] w)

/-- Splitting at an arbitrary cut gives the same total cost. -/
theorem MergeLaw.cost_append (h : MergeLaw d) (p q : List α) :
    cost d (p ++ q) = cost d p + cost d q + d p q := by
  induction p with
  | nil => simp [cost, h.nil_left]
  | cons i p ih =>
    rw [List.cons_append, cost, ih, cost]
    have e := h.chain [i] p q
    simp only [List.cons_append, List.nil_append] at e
    linarith only [e]

theorem MergeLaw.add_cost_le (h : MergeLaw d) (p q : List α) :
    cost d p + cost d q ≤ cost d (p ++ q) := by
  rw [h.cost_append]
  exact le_add_of_nonneg_right (h.nonneg p q)

theorem MergeLaw.le_cost_append (h : MergeLaw d) (p q : List α) :
    d p q ≤ cost d (p ++ q) := by
  rw [h.cost_append]
  exact le_add_of_nonneg_left (add_nonneg (h.cost_nonneg p) (h.cost_nonneg q))

/-- A linear bound when appending one entry gives a quadratic total. -/
theorem MergeLaw.cost_le_quadratic (h : MergeLaw d) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ (p : List α) (i : α), d p [i] ≤ K * (1 + p.length : ℝ))
    (p : List α) : cost d p ≤ K * (p.length : ℝ) ^ 2 := by
  induction p using List.reverseRecOn with
  | nil => simp [cost]
  | append_singleton p i ih =>
    rw [h.cost_append, h.cost_singleton, add_zero]
    refine (add_le_add ih (hb p i)).trans ?_
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith only [mul_nonneg hK (Nat.cast_nonneg (α := ℝ) p.length)]

/-- Pack `k` identical subintervals, each consisting of two equal arms. -/
theorem MergeLaw.pack (h : MergeLaw d) (i : α) (m k : ℕ) :
    k * d (List.replicate m i) (List.replicate m i) ≤
      cost d (List.replicate (2 * m * k) i) := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    have hb := h.le_cost_append (List.replicate m i) (List.replicate m i)
    rw [List.replicate_append_replicate, ← two_mul] at hb
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (add_le_add ih hb).trans ?_
    convert h.add_cost_le (List.replicate (2 * m * k) i) (List.replicate (2 * m) i) using 1
    rw [List.replicate_append_replicate, Nat.mul_succ]

namespace Path

variable {d : Path → Path → ℝ}

/-- The arm loss for a fixed choice of pulse sign. -/
def arm (d : Path → Path → ℝ) (i : Bool) (m : ℕ) : ℝ :=
  d (List.replicate m (.pulse i)) (List.replicate m (.pulse i))

/-- Use a whole number of two-arm groups in each run. This cofinal
subsequence removes any cost for remainders. -/
theorem pack_longBlock (h : MergeLaw d) (m k : ℕ) :
    2 * (k : ℝ) * (arm d true m + arm d false m) ≤
      cost d (pulses (longBlock (2 * m * k))) := by
  let x := List.replicate (2 * m * k) (Stroke.pulse true)
  let y := List.replicate (2 * m * (2 * k)) (Stroke.pulse false)
  have he : pulses (longBlock (2 * m * k)) = x ++ y ++ x := by
    simp [longBlock, pulses, X, Y, x, y, show 2 * (2 * m * k) = 2 * m * (2 * k) by ring]
  have hx : (k : ℝ) * arm d true m ≤ cost d x := h.pack _ _ _
  have hy : ((2*k : ℕ) : ℝ) * arm d false m ≤ cost d y := h.pack _ _ _
  rw [Nat.cast_mul, Nat.cast_ofNat] at hy
  rw [he]
  linarith only [hx, hy, h.add_cost_le x y, h.add_cost_le (x ++ y) x]

/-- The signed cost used for local replacements. -/
def net (d : Path → Path → ℝ) (I : Path → ℝ) (p : Path) : ℝ := cost d p - I p

theorem quadratic_net (h : MergeLaw d) {I : Path → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ (p : Path) (i : Stroke), d p [i] ≤ K * (1 + p.length : ℝ))
    (hi : Quadratic (I ∘ pulses)) : Quadratic (net d I ∘ pulses) := by
  obtain ⟨C, N, hi⟩ := hi
  refine ⟨K + C, N, ?_⟩
  intro w hw hn
  have hc := h.cost_le_quadratic hK hb (pulses w)
  rw [show (pulses w).length = w.length from List.length_map _] at hc
  rw [Function.comp_apply, net, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (hi w hw hn))
  rwa [abs_of_nonneg (h.cost_nonneg _)]

end Path
end UniqueCFT.Entropy.PulseWord
end
