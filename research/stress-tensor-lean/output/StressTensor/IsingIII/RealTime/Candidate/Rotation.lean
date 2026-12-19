module

public import StressTensor.IsingIII.RealTime.Candidate.Basic
public import StressTensor.Primary.Frame.Rotation
public import UniqueCFT.Conformal.Diamond.BoostGeometry
public import UniqueCFT.Conformal.Spectrum.Rotation

/-! The rotation parameter is half of the geometric angle in the chosen
Householder convention. A purely imaginary parameter in a time-space
plane gives an ordinary real boost of twice the rapidity parameter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Candidate

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WickRotationReconstruction
open Filter Matrix UniqueCFT.Radial
open scoped Topology

open UniqueCFT.Diamond
open UniqueCFT.GNS.Spectrum.SpatialRotation (matrix proper)

variable {i j : Fin 3}

/-- Entries of the complex rotation before conjugation by the Wick map. -/
def spin (i j : Fin 3) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun r a =>
  if r = i then Complex.cos (2*z) * axis a i - Complex.sin (2*z) * axis a j
  else if r = j then Complex.sin (2*z) * axis a i + Complex.cos (2*z) * axis a j
  else axis a r

theorem spin_real (hij : i ≠ j) (t : ℝ) :
    spin i j t = liftMatrix (Primary.Frame.rotation i j t) := by
  apply Matrix.ext
  intro r a
  have hc : planeTurn i j t (axis a) r = Primary.Frame.rotation i j t r a := by
    rw [← Primary.Frame.rotation_apply, axis, mulVec_single_one]
    rfl
  change spin i j t r a = (Primary.Frame.rotation i j t r a : ℂ)
  rw [← hc]
  by_cases hi : r = i
  · subst r
    simp [spin, planeTurn_i hij]
  by_cases hj : r = j
  · subst r
    simp [spin, hi, planeTurn_j hij]
  simp [spin, hi, hj, planeTurn_other hi hj]

def path (i j : Fin 3) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun r a =>
  b r * spin i j z r a / b a

theorem path_mul (hij : i ≠ j) (t : ℝ) (r a : Fin 3) :
    path i j t r a * b a = b r * Primary.Frame.rotation i j t r a := by
  unfold path
  rw [div_mul_cancel₀ _ (b_ne a), spin_real hij]
  rfl

theorem spin_zero (i j : Fin 3) : spin i j 0 = 1 := by
  apply Matrix.ext
  intro r a
  by_cases hi : r = i
  · subst r
    simp [spin, axis, Pi.single_apply, Matrix.one_apply, apply_ite Complex.ofReal]
  by_cases hj : r = j
  · subst r
    simp [spin, hi, axis, Pi.single_apply, Matrix.one_apply, apply_ite Complex.ofReal]
  simp [spin, hi, hj, axis, Pi.single_apply, Matrix.one_apply, apply_ite Complex.ofReal]

theorem path_zero (i j : Fin 3) : path i j 0 = 1 := by
  apply Matrix.ext
  intro r a
  by_cases h : r = a
  · subst r
    simp [path, spin_zero, b_ne]
  simp [path, spin_zero, h]

theorem path_boost (k : Fin 2) (t : ℝ) :
    path 0 k.succ (t * Complex.I) = liftMatrix (boostMatrix k (2*t)) := by
  apply Matrix.ext
  intro r a
  fin_cases k <;> fin_cases r <;> fin_cases a <;>
    norm_num [path, spin, axis, Pi.single_apply, b, liftMatrix, boostMatrix,
      ← mul_assoc, Complex.cos_mul_I, Complex.sin_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem path_spatial (t : ℝ) :
    path 1 2 t = liftMatrix (matrix (Circle.exp (-(2*t)))) := by
  have hr := Complex.exp_ofReal_mul_I_re (-(2*t))
  have hi := Complex.exp_ofReal_mul_I_im (-(2*t))
  rw [Real.cos_neg] at hr
  rw [Real.sin_neg] at hi
  simp only [matrix, Circle.coe_exp, hr, hi]
  apply Matrix.ext
  intro r a
  fin_cases r <;> fin_cases a <;>
    norm_num [path, spin, axis, Pi.single_apply, b, liftMatrix]

theorem path_proper (hij : i < j) (t : ℝ) :
    ∃ L, IsProperOrthochronous L ∧ path i j (t * b i) = liftMatrix L := by
  fin_cases i <;> fin_cases j <;> try exact (not_lt_of_ge (by decide) hij).elim
  · exact ⟨_, boostMatrix_proper 0 (2*t), path_boost 0 t⟩
  · exact ⟨_, boostMatrix_proper 1 (2*t), path_boost 1 t⟩
  · refine ⟨_, proper (Circle.exp (-(2*t))), ?_⟩
    change path 1 2 ((t : ℂ) * b 1) = _
    rw [show b 1 = 1 by simp [b], mul_one, path_spatial]

variable {n : ℕ}

theorem wick_entry (Y : Config 2 n) (k : Fin n) (a : Fin 3) :
    wickRotate Y k a = b a * Y k a := by
  by_cases h : a = 0 <;> simp [wickRotate, b, h]

theorem path_wick (hij : i ≠ j) (t : ℝ) (Y : Config 2 n) :
    act (path i j t) (wickRotate (-Y)) =
      wickRotate (-(fun k => planeTurn i j t (Y k))) := by
  funext k r
  rw [wick_entry, Pi.neg_apply, Pi.neg_apply, ← Primary.Frame.rotation_apply]
  change (∑ a, path i j t r a * wickRotate (-Y) k a) =
    b r * (↑(-(∑ a, Primary.Frame.rotation i j t r a * Y k a)) : ℂ)
  rw [Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [wick_entry, ← mul_assoc, path_mul hij, Pi.neg_apply, Pi.neg_apply,
    Complex.ofReal_neg, Complex.ofReal_mul]
  ring

end StressTensor.IsingIII.RealTime.Candidate
end
