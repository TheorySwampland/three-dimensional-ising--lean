module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The ten infinitesimal conformal motions used in a two-window
reciprocity test. Each motion acts on both arguments with the same
constant parameter. All variable coefficients multiply the test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

abbrev Point := Fin 3 → ℝ
abbrev Pair := Point × Point

/-- The three axes are indexed from zero. -/
inductive Motion where
  | translation (j : Fin 3)
  | rotation (j k : Fin 3)
  | dilation
  | special (j : Fin 3)
deriving DecidableEq

open Motion

/-- The ten independent motions, with each rotation plane used once. -/
def ten : Finset Motion :=
  {translation 0, translation 1, translation 2, rotation 0 1, rotation 0 2,
    rotation 1 2, dilation, special 0, special 1, special 2}

theorem sum_ten {A : Type*} [AddCommMonoid A] (f : Motion → A) :
    ∑ v ∈ ten, f v =
      f (translation 0) + (f (translation 1) + (f (translation 2) +
      (f (rotation 0 1) + (f (rotation 0 2) + (f (rotation 1 2) +
      (f dilation + (f (special 0) + (f (special 1) + f (special 2))))))))) := by
  simp [ten]

/-- Euclidean squared length in the three spacetime coordinates. -/
def sq (z : Point) : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

@[simp] theorem sq_zero : sq 0 = 0 := by simp [sq]

theorem sq_sub_comm (x y : Point) : sq (x - y) = sq (y - x) := by
  simp only [sq, Pi.sub_apply]
  ring

/-- Infinitesimal displacement. -/
def vector : Motion → Point → Point
  | translation j, _ => Pi.single j 1
  | rotation j k, z => z k • Pi.single j 1 - z j • Pi.single k 1
  | dilation, z => z
  | special j, z => (2 * z j) • z - sq z • Pi.single j 1

/-- Infinitesimal logarithmic length factor. -/
def scale : Motion → Point → ℝ
  | translation _, _ => 0
  | rotation _ _, _ => 0
  | dilation, _ => 1
  | special j, z => 2 * z j

/-- A polynomial of degree at most two in each of the two arguments. -/
def coefficient : Motion → Pair → ℝ
  | translation j, (x, y) => sq x * y j - sq y * x j
  | rotation j k, (x, y) => 2 * (x j * y k - x k * y j)
  | dilation, (x, y) => sq y - sq x
  | special j, (x, y) => x j - y j

/-- At each fixed pair of points the resulting vector field vanishes
at both marked points and has opposite scales there. -/
theorem weighted_vector (x y z : Point) :
    ∑ v ∈ ten, coefficient v (x, y) • vector v z =
      sq (z - y) • (z - x) - sq (z - x) • (z - y) := by
  rw [sum_ten]
  funext i
  fin_cases i <;> simp [coefficient, vector, sq] <;> ring

theorem weighted_scale_left (x y : Point) :
    ∑ v ∈ ten, scale v x * coefficient v (x, y) = sq (x - y) := by
  simp [sum_ten, coefficient, scale, sq]
  ring

theorem weighted_scale_right (x y : Point) :
    ∑ v ∈ ten, scale v y * coefficient v (x, y) = -sq (x - y) := by
  simp [sum_ten, coefficient, scale, sq]
  ring

/-- Tangent vector on the two-point configuration space. -/
def tangent (v : Motion) (p : Pair) : Pair := (vector v p.1, vector v p.2)

theorem weighted_tangent (p : Pair) : ∑ v ∈ ten, coefficient v p • tangent v p = 0 := by
  rcases p with ⟨x, y⟩
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, tangent, Prod.fst_zero]
    rw [weighted_vector]
    simp
  · simp only [Prod.snd_sum, Prod.smul_snd, tangent, Prod.snd_zero]
    rw [weighted_vector]
    simp

end UniqueCFT.Selection.ChartWard
end
