module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Separation of the mollified insertion chain and its endpoint supports in (A33). -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The center of insertion `i` in a row of spacing `t` in direction `ν`. -/
def insertionRowCenter (origin ν : E) (t : ℝ) {M : ℕ} (i : Fin M) : E :=
  origin + ((i.val : ℝ) * t) • ν

theorem insertionRow_natDist_eq_abs_sub {M : ℕ} (i j : Fin M) :
    (Nat.dist i.val j.val : ℝ) = |(j.val : ℝ) - (i.val : ℝ)| := by
  rcases le_total i.val j.val with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hji, Nat.cast_sub hji,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]

theorem insertionRowCenter_dist (origin ν : E) (hν : ‖ν‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    {M : ℕ} (i j : Fin M) :
    dist (insertionRowCenter origin ν t i) (insertionRowCenter origin ν t j) =
      t * (Nat.dist i.val j.val : ℝ) := by
  rw [insertionRowCenter, insertionRowCenter, dist_add_left, dist_eq_norm, ← sub_smul,
    norm_smul, hν, mul_one, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg ht,
    abs_sub_comm, ← insertionRow_natDist_eq_abs_sub i j, mul_comm]

/-- Displacing each center by at most one eighth of the spacing preserves at
least three quarters of the separation of each pair of distinct centers. -/
theorem insertionRow_gap_le_dist (origin ν : E) (hν : ‖ν‖ = 1)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : ε ≤ t / 8) {M : ℕ} {i j : Fin M} (hij : i ≠ j)
    {x y : E} (hx : dist x (insertionRowCenter origin ν t i) ≤ ε)
    (hy : dist y (insertionRowCenter origin ν t j) ≤ ε) :
    (3 / 4) * t * (Nat.dist i.val j.val : ℝ) ≤ dist x y := by
  have hdist := dist_triangle4_left x y (insertionRowCenter origin ν t i)
    (insertionRowCenter origin ν t j)
  rw [insertionRowCenter_dist origin ν hν ht] at hdist
  have hgap : 1 ≤ (Nat.dist i.val j.val : ℝ) := by
    exact_mod_cast (Nat.dist_pos_of_ne (fun h => hij (Fin.ext h)))
  nlinarith [mul_le_mul_of_nonneg_left hgap ht]

/-- A coordinate offset lower bounds distance to any point of a ball about the
separated center, after subtracting the ball radius. -/
theorem insertionRow_offset_le_dist (π : E →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1)
    {a x center : E} {ρ ε : ℝ} (ha : ρ ≤ |π a - π center|)
    (hx : dist x center ≤ ε) : ρ - ε ≤ dist a x := by
  have hcontract (u v : E) : dist (π u) (π v) ≤ dist u v := by
    calc
      dist (π u) (π v) ≤ ‖π‖ * dist u v := π.dist_le_opNorm u v
      _ ≤ dist u v := by simpa using mul_le_mul_of_nonneg_right hπ (dist_nonneg (x := u) (y := v))
  rw [← Real.dist_eq] at ha
  linarith [dist_triangle (π a) (π x) (π center), hcontract a x, hcontract x center]

/-- With `m` reflected and `n` positive insertions, each center is at least
half a spacing from the corresponding endpoint translation boundary. A
translated endpoint whose original time is at least `ρ` clears the mollified
row by at least `ρ + t / 2 - ε`. -/
theorem reflectedInsertionRow_endpoint_gap_le_dist (π : E →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1)
    (ν : E) (hν : π ν = 1) {t ε ρ : ℝ} (ht : 0 ≤ t) {m n : ℕ} (i : Fin (m + n))
    {a x : E} (ha : π a ≤ -((m : ℝ) * t) - ρ ∨ (n : ℝ) * t + ρ ≤ π a)
    (hx : dist x (insertionRowCenter (((1 / 2 - (m : ℝ)) * t) • ν) ν t i) ≤ ε) :
    ρ + t / 2 - ε ≤ dist a x := by
  let center := insertionRowCenter (((1 / 2 - (m : ℝ)) * t) • ν) ν t i
  have hc : π center = ((i.val : ℝ) + 1 / 2 - (m : ℝ)) * t := by
    simp [center, insertionRowCenter, hν, smul_eq_mul]
    ring
  have hilower : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hiupper : (i.val : ℝ) + 1 ≤ (m : ℝ) + (n : ℝ) := by
    exact_mod_cast i.isLt
  have hleft : -((m : ℝ) * t) + t / 2 ≤ π center := by
    rw [hc]
    nlinarith [mul_nonneg hilower ht]
  have hright : π center ≤ (n : ℝ) * t - t / 2 := by
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_right hiupper ht]
  apply insertionRow_offset_le_dist π hπ _ hx
  rcases ha with ha | ha
  · linarith [neg_le_abs (π a - π center)]
  · linarith [le_abs_self (π a - π center)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
