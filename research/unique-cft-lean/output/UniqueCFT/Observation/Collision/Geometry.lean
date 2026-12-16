module

public import UniqueCFT.Observation.Collision.Dyadic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Neighbors and isolated pairs

The isolation test is symmetric. A point whose closest neighbor fails
that test has a third point nearby, even when the obstruction lies on
the opposite side of the original point.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

/-- Separation factor for small clusters. -/
structure Geometry where
  s : Regime
  A : ℝ
  large : 4 ≤ A

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ} {x : Fin n → X}
    {i j k q : Fin n}

/-- Distances on the support of the derivative are bounded below. -/
def Separated (ε : ℝ) (x : Fin n → X) : Prop :=
  ∀ i j, j ≠ i → ε ≤ dist (x i) (x j)

/-- A closest label to `i`. Ties are allowed. -/
def Nearest (x : Fin n → X) (i j : Fin n) : Prop :=
  j ≠ i ∧ ∀ k, k ≠ i → dist (x i) (x j) ≤ dist (x i) (x k)

/-- Choose the third point relative to the second label. -/
def Third (x : Fin n → X) (i j k : Fin n) : Prop :=
  k ≠ i ∧ k ≠ j ∧ ∀ q, q ≠ i → q ≠ j → dist (x j) (x k) ≤ dist (x j) (x q)

/-- Choose the fourth point relative to the first label. -/
def Fourth (x : Fin n → X) (i j k q : Fin n) : Prop :=
  q ≠ i ∧ q ≠ j ∧ q ≠ k ∧
    ∀ u, u ≠ i → u ≠ j → u ≠ k → dist (x i) (x q) ≤ dist (x i) (x u)

/-- The larger of the two internal distances of the triple. -/
def span (x : Fin n → X) (i j k : Fin n) : ℝ :=
  max (dist (x i) (x j)) (dist (x j) (x k))

private theorem nearest_among (x : Fin n → X) (i : Fin n) {P : Fin n → Prop}
    (h : ∃ j, P j) : ∃ j, P j ∧ ∀ k, P k → dist (x i) (x j) ≤ dist (x i) (x k) := by
  classical
  obtain ⟨j, hj⟩ := h
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P)
    (fun v => dist (x i) (x v)) ⟨j, by simp [hj]⟩
  exact ⟨k, (Finset.mem_filter.mp hk).2, fun q hq => hmin q (by simp [hq])⟩

theorem nearest_exists (x : Fin n → X) {i : Fin n} (h : ∃ j, j ≠ i) :
    ∃ j, Nearest x i j := nearest_among x i h

theorem third_exists (x : Fin n → X) {i j : Fin n} (h : ∃ k, k ≠ i ∧ k ≠ j) :
    ∃ k, Third x i j k := by
  obtain ⟨k, ⟨hi, hj⟩, hm⟩ := nearest_among x j h
  exact ⟨k, hi, hj, fun q hq hq' => hm q ⟨hq, hq'⟩⟩

theorem fourth_exists (x : Fin n → X) {i j k : Fin n}
    (h : ∃ q, q ≠ i ∧ q ≠ j ∧ q ≠ k) : ∃ q, Fourth x i j k q := by
  obtain ⟨q, ⟨hi, hj, hk⟩, hm⟩ := nearest_among x i h
  exact ⟨q, hi, hj, hk, fun u hu hu' hu'' => hm u ⟨hu, hu', hu''⟩⟩

namespace Geometry

variable (g : Geometry)

theorem A_pos : 0 < g.A := by linarith [g.large]

/-- Small compared with the outer box. -/
def small (d : ℝ) : Prop := g.A * ((g.A + 1) * d) < g.s.l

/-- No nearby active neighbor. -/
def alone (x : Fin n → X) (i : Fin n) : Prop :=
  ∀ j, j ≠ i → ¬g.small (dist (x i) (x j))

/-- The two labels are closer to each other than to every third label
by the chosen separation factor. -/
def isolated (x : Fin n → X) (i j : Fin n) : Prop :=
  j ≠ i ∧ g.small (dist (x i) (x j)) ∧ ∀ k, k ≠ i → k ≠ j →
    g.A * dist (x i) (x j) < dist (x i) (x k) ∧
    g.A * dist (x i) (x j) < dist (x j) (x k)

/-- No third label at distance less than `l / A` from the second. -/
def outerPair (x : Fin n → X) (i j : Fin n) : Prop :=
  ∀ k, k ≠ i → k ≠ j → g.s.l ≤ g.A * dist (x j) (x k)

/-- No fourth label within the outer width of the first. -/
def outerTriple (x : Fin n → X) (i j k : Fin n) : Prop :=
  ∀ q, q ≠ i → q ≠ j → q ≠ k → g.s.l ≤ dist (x i) (x q)

theorem small_mono {a b : ℝ} (h : a ≤ b) (hb : g.small b) : g.small a :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by linarith [g.large])) g.A_pos.le) hb

theorem small_lt {d : ℝ} (hd : 0 ≤ d) (hs : g.small d) : d < g.s.l := by
  apply lt_of_le_of_lt _ hs
  exact (le_mul_of_one_le_left hd (show 1 ≤ g.A + 1 by linarith [g.large])).trans
    (le_mul_of_one_le_left (mul_nonneg (by linarith [g.large]) hd) (by linarith [g.large]))

theorem isolated_symm (h : g.isolated x i j) : g.isolated x j i := by
  unfold isolated
  rw [dist_comm (x j) (x i)]
  exact ⟨h.1.symm, h.2.1, fun k hk hk' => (h.2.2 k hk' hk).symm⟩

theorem isolated_nearest (h : g.isolated x i j) : Nearest x i j := by
  refine ⟨h.1, fun k hk => ?_⟩
  by_cases he : k = j
  · subst k; exact le_rfl
  · exact (le_mul_of_one_le_left dist_nonneg (show 1 ≤ g.A by linarith [g.large])).trans
      (h.2.2 k hk he).1.le

theorem isolated_unique (h : g.isolated x i j) (hk : Nearest x i k) : k = j := by
  by_contra he
  have h₁ := (h.2.2 k hk.1 he).1
  have h₂ := hk.2 j h.1
  exact not_lt_of_ge ((h₂.trans
    (le_mul_of_one_le_left dist_nonneg (show 1 ≤ g.A by linarith [g.large])))) h₁

/-- Failure of isolation forces an additional label close to `j`. -/
theorem third_close (hji : j ≠ i) (hd : g.small (dist (x i) (x j)))
    (hn : ¬g.isolated x i j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ dist (x j) (x k) ≤ (g.A + 1) * dist (x i) (x j) := by
  by_contra! h
  refine hn ⟨hji, hd, fun k hi hj => ?_⟩
  have h₁ := h k hi hj
  have h₂ := dist_triangle (x j) (x i) (x k)
  rw [dist_comm (x j) (x i)] at h₂
  constructor <;> linarith [dist_nonneg (x := x i) (y := x j)]

theorem isolated_of_outerPair (hn : Nearest x i j) (hd : g.small (dist (x i) (x j)))
    (hs : g.outerPair x i j) : g.isolated x i j := by
  by_contra h
  obtain ⟨k, hk, hk', hd'⟩ := g.third_close hn.1 hd h
  exact (not_le_of_gt hd) ((hs k hk hk').trans (mul_le_mul_of_nonneg_left hd' g.A_pos.le))

theorem near_third_le (hn : Nearest x i j) (hd : g.small (dist (x i) (x j)))
    (ht : Third x i j k) (h : ¬g.isolated x i j) :
    dist (x j) (x k) ≤ (g.A + 1) * dist (x i) (x j) := by
  obtain ⟨q, hq, hq', hd'⟩ := g.third_close hn.1 hd h
  exact (ht.2.2 q hq hq').trans hd'

theorem span_small (hd : g.small (dist (x i) (x j)))
    (hs : g.A * dist (x j) (x k) < g.s.l) : g.A * span x i j k < g.s.l := by
  rw [span, mul_max_of_nonneg _ _ g.A_pos.le]
  exact max_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left dist_nonneg (by linarith [g.large])) g.A_pos.le) hd) hs

end Geometry
end UniqueCFT.Observation.Collision
end
