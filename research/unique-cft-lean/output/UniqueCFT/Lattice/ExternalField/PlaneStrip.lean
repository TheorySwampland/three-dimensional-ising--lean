module

public import UniqueCFT.Lattice.PlaneShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A one-dimensional cover of a rectangular layer

Inside a strip of thickness proportional to `h` around the four sides,
only the coordinate along the chosen side needs to be subdivided. The
number of cells is therefore linear in the aspect ratio, including at
corners and for rectangles with a vanishing side length.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The first two bits select a side. The remaining index selects a
length-`h` interval in the tangential direction. -/
abbrev StripIndex (l t h : ℝ) := Bool × Bool × Fin (⌊max l t / h + 30⌋₊ + 1)

def stripInterval (h : ℝ) (k : ℕ) (z : ℝ) : Prop :=
  (k : ℝ) * h ≤ z ∧ z < ((k : ℝ) + 1) * h

/-- Membership is horizontal. Height is controlled separately. -/
def inStrip (ω : Circle × ℂ) (x y l t h : ℝ) (p : StripIndex l t h) (i : Site) : Prop :=
  if p.1 then
    |X ω i - (x + if p.2.1 then l else 0)| ≤ 15 * h ∧
      stripInterval h p.2.2.val (Y ω i - y + 15 * h)
  else
    |Y ω i - (y + if p.2.1 then t else 0)| ≤ 15 * h ∧
      stripInterval h p.2.2.val (X ω i - x + 15 * h)

variable {ω : Circle × ℂ} {x y l t h : ℝ} {i j : Site}

private theorem interval_cover {z : ℝ} (hh : 0 < h) (hz : 0 ≤ z)
    (hu : z ≤ max l t + 30 * h) :
    ∃ k : Fin (⌊max l t / h + 30⌋₊ + 1), stripInterval h k.val z := by
  have hdiv : z / h ≤ max l t / h + 30 := by
    rw [div_le_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne']
    exact hu
  refine ⟨⟨⌊z / h⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hdiv)⟩, ?_⟩
  exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hz hh.le)),
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)⟩

theorem exists_strip (hh : 0 < h) (hi : |r ω x y l t i| ≤ 15 * h) :
    ∃ p : StripIndex l t h, inStrip ω x y l t h p i := by
  rw [r, abs_le] at hi
  obtain ⟨hd, hu⟩ := hi
  simp only [max_le_iff] at hu
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hu
  obtain ⟨a, ha⟩ := interval_cover (l := l) (t := t) (z := X ω i - x + 15 * h)
    hh (by linarith only [hx]) (by linarith only [hx', le_max_left l t])
  obtain ⟨b, hb⟩ := interval_cover (l := l) (t := t) (z := Y ω i - y + 15 * h)
    hh (by linarith only [hy]) (by linarith only [hy', le_max_right l t])
  simp only [le_max_iff] at hd
  rcases hd with (h₁ | h₁) | (h₁ | h₁)
  · exact ⟨(true, false, b), by simp [inStrip, hb, abs_le]; constructor <;> linarith only [h₁, hx]⟩
  · exact ⟨(true, true, b), by simp [inStrip, hb, abs_le]; constructor <;> linarith only [h₁, hx']⟩
  · exact ⟨(false, false, a), by simp [inStrip, ha, abs_le]; constructor <;> linarith only [h₁, hy]⟩
  · exact ⟨(false, true, a), by simp [inStrip, ha, abs_le]; constructor <;> linarith only [h₁, hy']⟩

private theorem interval_width {k : ℕ} {z w c : ℝ}
    (hz : stripInterval h k (z - c + 15 * h)) (hw : stripInterval h k (w - c + 15 * h)) :
    |z - w| ≤ 30 * h := by
  rw [abs_le]
  constructor <;> linarith only [hz.1, hz.2, hw.1, hw.2]

private theorem strip_width {z w c : ℝ} (hz : |z - c| ≤ 15 * h) (hw : |w - c| ≤ 15 * h) :
    |z - w| ≤ 30 * h := by
  rw [abs_le] at hz hw ⊢
  constructor <;> linarith only [hz.1, hz.2, hw.1, hw.2]

theorem inStrip.width {p : StripIndex l t h} (hi : inStrip ω x y l t h p i)
    (hj : inStrip ω x y l t h p j) :
    |X ω i - X ω j| ≤ 30 * h ∧ |Y ω i - Y ω j| ≤ 30 * h := by
  unfold inStrip at hi hj
  split at hi <;> rename_i he
  · rw [ite_eq_left he] at hj
    exact ⟨strip_width hi.1 hj.1, interval_width hi.2 hj.2⟩
  · rw [ite_eq_right he] at hj
    exact ⟨interval_width hi.2 hj.2, strip_width hi.1 hj.1⟩

theorem strip_count (hl : 0 ≤ l) (hh : 0 < h) (t : ℝ) :
    (Fintype.card (StripIndex l t h) : ℝ) ≤ 124 * (1 + max l t / h) := by
  have hr := div_nonneg (hl.trans (le_max_left l t)) hh.le
  have hn := Nat.floor_le (show 0 ≤ max l t / h + 30 by positivity)
  simp only [StripIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast
  linarith only [hr, hn]

end UniqueCFT.PlaneShell
end
