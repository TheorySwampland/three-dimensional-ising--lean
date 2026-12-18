module

public import StressTensor.ThreePoint.Basic
public import StressTensor.Sampling
public import StressTensor.TwoPoint.Geometry
public import UniqueCFT.Conformal.LowOrderInversion
public import UniqueCFT.Conformal.Radial.FactorGeometry

/-! Dividing the one-stress three-point function by the prescribed radial
factor leaves a functional that transforms only on its polarization. -/

@[expose] public section
noncomputable section
namespace StressTensor.ThreePoint

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {Δ : ℝ} {K : MixedKernel} {u x y : Point 2} {Q : Tensor} {r : ℝ}

def weight (Δ : ℝ) (u x y : Point 2) : ℝ :=
  radius (x - y) ^ (3 - 2 * Δ) / (radius (u - x) ^ 3 * radius (u - y) ^ 3)

def reduced (Δ : ℝ) (K : MixedKernel) (u x y : Point 2) (A : Tensor) : ℝ :=
  K 1 2 ![u] ![x, y] ![A] / weight Δ u x y

theorem weight_pos (Δ : ℝ) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    0 < weight Δ u x y :=
  div_pos (Real.rpow_pos_of_pos (radius_pos_of_ne _ (sub_ne_zero.mpr hxy)) _)
    (mul_pos (pow_pos (radius_pos_of_ne _ (sub_ne_zero.mpr hux)) _)
      (pow_pos (radius_pos_of_ne _ (sub_ne_zero.mpr huy)) _))

theorem scaled_radius (hr : 0 < r) (x : Point 2) : radius (r • x) = r * radius x := by
  apply (sq_eq_sq₀ (show 0 ≤ radius (r • x) from Real.sqrt_nonneg _)
    (mul_nonneg hr.le (show 0 ≤ radius x from Real.sqrt_nonneg _))).mp
  rw [radius_sq, sqLength_smul, mul_pow, radius_sq]

theorem similarity_radius (hr : 0 < r) (hQ : Q.transpose * Q = 1) (v x y : Point 2) :
    radius ((r • Q.mulVec x + v) - (r • Q.mulVec y + v)) = r * radius (x - y) := by
  rw [add_sub_add_right_eq_sub, ← smul_sub, ← Matrix.mulVec_sub, scaled_radius hr,
    StressTensor.TwoPoint.radius_mulVec hQ]

private theorem power_sub (hr : 0 < r) (Δ : ℝ) :
    r ^ (3 - 2 * Δ) = r ^ 3 / r ^ (2 * Δ) := by
  rw [Real.rpow_sub hr]
  norm_num

theorem weight_similarity (hr : 0 < r) (hQ : Q.transpose * Q = 1) (v u x y : Point 2) :
    weight Δ (r • Q.mulVec u + v) (r • Q.mulVec x + v) (r • Q.mulVec y + v) =
      r ^ (-(3 + 2 * Δ)) * weight Δ u x y := by
  have hw := (Real.rpow_pos_of_pos hr (2 * Δ)).ne'
  have hn : 0 ≤ radius (x - y) := Real.sqrt_nonneg _
  simp only [weight, similarity_radius hr hQ v, Real.mul_rpow hr.le hn, power_sub hr,
    Real.rpow_neg hr.le, Real.rpow_add hr]
  norm_num
  simp only [mul_pow, div_eq_mul_inv, mul_inv]
  field_simp

theorem weight_inversion (hu : u ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    weight Δ (Kelvin.inv u) (Kelvin.inv x) (Kelvin.inv y) =
      radius u ^ 6 * (radius x ^ (2 * Δ) * radius y ^ (2 * Δ)) * weight Δ u x y := by
  have hu' := radius_pos_of_ne _ hu
  have hx' := radius_pos_of_ne _ hx
  have hy' := radius_pos_of_ne _ hy
  have hw := (Real.rpow_pos_of_pos hx' (2 * Δ)).ne'
  have hz := (Real.rpow_pos_of_pos hy' (2 * Δ)).ne'
  have hn : 0 ≤ radius (x - y) := Real.sqrt_nonneg _
  rw [weight, Kelvin.inv, Kelvin.inv, Kelvin.inv, radius_sub_inversion hx hy,
    radius_sub_inversion hu hx, radius_sub_inversion hu hy,
    Real.div_rpow hn (mul_nonneg hx'.le hy'.le), Real.mul_rpow hx'.le hy'.le,
    power_sub hx', power_sub hy', weight]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_pow, mul_pow]
  field_simp

private theorem map_pair {α β : Type*} (f : α → β) (x y : α) :
    (fun i => f (![x, y] i)) = ![f x, f y] := by
  funext i
  fin_cases i <;> rfl

private theorem map_single {α β : Type*} (f : α → β) (u : α) :
    (fun i => f (![u] i)) = ![f u] := by
  funext i
  fin_cases i
  rfl

theorem reduced_similarity (hP : IsPrimary Δ K)
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r) (v : Point 2) (A : Tensor) :
    reduced Δ K (r • Q.mulVec u + v) (r • Q.mulVec x + v) (r • Q.mulVec y + v)
        (transform Q A) = reduced Δ K u x y A := by
  have h := (hP 1 2 ![u] ![x, y] (separated_triple hux huy hxy) ![A]).1 Q v r hQ hr
  rw [map_single (fun z => r • Q.mulVec z + v) u, map_pair (fun z => r • Q.mulVec z + v) x y,
    map_single (transform Q) A, Nat.cast_one, Nat.cast_ofNat, mul_one] at h
  rw [reduced, weight_similarity hr hQ, h, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr _).ne']
  rfl

theorem reduced_translate (hP : IsPrimary Δ K)
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (v : Point 2) (A : Tensor) :
    reduced Δ K (u - v) (x - v) (y - v) A = reduced Δ K u x y A := by
  simpa only [sub_eq_add_neg, Matrix.one_mulVec, one_smul, transform,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using
    reduced_similarity hP hux huy hxy (Q := 1) (by simp) zero_lt_one (-v) A

theorem reduced_inversion (hP : IsPrimary Δ K)
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (hu : u ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (A : Tensor) :
    reduced Δ K (Kelvin.inv u) (Kelvin.inv x) (Kelvin.inv y)
      (transform (inversionMatrix u) A) = reduced Δ K u x y A := by
  have h := (hP 1 2 ![u] ![x, y] (separated_triple hux huy hxy) ![A]).2
    (by intro i; fin_cases i; exact hu) (by intro i; fin_cases i <;> assumption)
  have hA : (fun i : Fin 1 => transform (inversionMatrix (![u] i)) (![A] i)) =
      ![transform (inversionMatrix u) A] := by funext i; fin_cases i; rfl
  have hc := mul_pos (pow_pos (radius_pos_of_ne _ hu) 6)
    (mul_pos (Real.rpow_pos_of_pos (radius_pos_of_ne _ hx) (2 * Δ))
      (Real.rpow_pos_of_pos (radius_pos_of_ne _ hy) (2 * Δ)))
  rw [map_single (fun z => (radius z ^ 2)⁻¹ • z) u,
    map_pair (fun z => (radius z ^ 2)⁻¹ • z) x y, hA,
    Fin.prod_univ_one, Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [reduced, weight_inversion hu hx hy, Kelvin.inv, Kelvin.inv, Kelvin.inv, h,
    mul_div_mul_left _ _ hc.ne']
  rfl

end StressTensor.ThreePoint
end
