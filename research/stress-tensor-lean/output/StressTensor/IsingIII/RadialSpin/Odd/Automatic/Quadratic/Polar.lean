module

public import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Polarizing a quadratic tensor subject to the cubic equation obtained
from conservation. The four indices of the coefficients come in two
symmetric pairs, and the first pair is trace-free. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic.Quadratic

open QFTInfra.Foundation UniqueCFT UniqueCFT.Radial

abbrev Form := Fin 3 → Fin 3 → Point 2 →ₗ[ℝ] Point 2 →ₗ[ℝ] ℝ

variable (B : Form)

def coeff (i j k l : Fin 3) : ℝ := B i j (axis k) (axis l)

def contraction (j k : Fin 3) : ℝ := ∑ i, coeff B i j i k

theorem coeff_symm (hb : ∀ i j x y, B i j x y = B i j y x)
    (hs : ∀ i j x, B i j x x = B j i x x) (i j k l : Fin 3) :
    coeff B i j k l = coeff B j i k l := by
  have h := hs i j (axis k + axis l)
  simp only [map_add, LinearMap.add_apply, hb i j (axis l) (axis k),
    hb j i (axis l) (axis k)] at h
  unfold coeff
  linarith only [h, hs i j (axis k), hs i j (axis l)]

theorem coeff_trace (hb : ∀ i j x y, B i j x y = B i j y x)
    (ht : ∀ x, (∑ i, B i i x x) = 0) (k l : Fin 3) :
    (∑ i, coeff B i i k l) = 0 := by
  have h := ht (axis k + axis l)
  simp only [map_add, LinearMap.add_apply, fun i => hb i i (axis l) (axis k),
    Finset.sum_add_distrib, ht] at h
  unfold coeff
  linarith only [h]

private def row (j : Fin 3) (x y z : Point 2) : ℝ :=
  ∑ i, x i * B i j y z

private def div (j : Fin 3) (x : Point 2) : ℝ :=
  ∑ i, B i j (axis i) x

private theorem add_left (j : Fin 3) (x y u v : Point 2) :
    row B j (x+y) u v = row B j x u v + row B j y u v := by
  simp only [row, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem add_mid (j : Fin 3) (x y u v : Point 2) :
    row B j u (x+y) v = row B j u x v + row B j u y v := by
  simp only [row, map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib]

private theorem add_right (j : Fin 3) (x y u v : Point 2) :
    row B j u v (x+y) = row B j u v x + row B j u v y := by
  simp only [row, map_add, mul_add, Finset.sum_add_distrib]

private theorem div_add (j : Fin 3) (x y : Point 2) :
    div B j (x+y) = div B j x + div B j y := by
  simp only [div, map_add, Finset.sum_add_distrib]

private theorem mixed (hb : ∀ i j x y, B i j x y = B i j y x)
    (hd : ∀ x j, sqLength x * (∑ i, B i j (axis i) x) = 2 * ∑ i, x i * B i j x x)
    (j : Fin 3) (x y z : Point 2) :
    (x ⬝ᵥ y) * div B j z + (y ⬝ᵥ z) * div B j x + (z ⬝ᵥ x) * div B j y =
      2 * (row B j x y z + row B j y z x + row B j z x y) := by
  have hr (p q r) : row B j p q r = row B j p r q :=
    Finset.sum_congr rfl fun i _ => congrArg (p i * ·) (hb i j q r)
  have h (u) : (u ⬝ᵥ u) * div B j u = 2 * row B j u u u := hd u j
  have hxyz := h (x+y+z)
  have hxy := h (x+y)
  have hyz := h (y+z)
  have hzx := h (z+x)
  simp only [dotProduct_add, add_dotProduct, add_left, add_mid, add_right, div_add,
    dotProduct_comm y x, dotProduct_comm z y, dotProduct_comm x z,
    hr x z y, hr y x z, hr z y x] at hxyz hxy hyz hzx
  linear_combination (hxyz - hxy - hyz - hzx + h x + h y + h z) / 2

private theorem axis_row (j a b c : Fin 3) :
    row B j (axis a) (axis b) (axis c) = coeff B a j b c := by
  simp [row, axis, Pi.single_apply, coeff]

/-- The coefficient identity, valid also for repeated indices. -/
theorem polarized (hb : ∀ i j x y, B i j x y = B i j y x)
    (hd : ∀ x j, sqLength x * (∑ i, B i j (axis i) x) = 2 * ∑ i, x i * B i j x x)
    (j a b c : Fin 3) :
    axis b a * contraction B j c + axis c b * contraction B j a +
      axis a c * contraction B j b =
      2 * (coeff B a j b c + coeff B b j c a + coeff B c j a b) := by
  have h := mixed B hb hd j (axis a) (axis b) (axis c)
  rw [axis_dot, axis_dot, axis_dot, axis_row, axis_row, axis_row] at h
  exact h

end StressTensor.IsingIII.RadialSpin.Odd.Automatic.Quadratic
end
