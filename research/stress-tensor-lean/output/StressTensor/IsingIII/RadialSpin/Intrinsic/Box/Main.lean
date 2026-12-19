module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Basic
public import StressTensor.IsingIII.DoubleCone.Basic
public import UniqueCFT.Conformal.Kelvin.Test
public import UniqueCFT.Conformal.Radial.TurnGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Invert the rescaled exterior configuration in the sphere and then
use the Euclidean chart. Both required coordinates stay positive and
strictly ordered throughout the contraction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory UniqueCFT
open Filter Set
open scoped Topology
open UniqueCFT.Radial

variable {n : ℕ} {Y : Config 2 n} {r : ℝ}

theorem boxDenom_pos {x : Point 2} (hx : 2 < -(x 0)) (r : ℝ) : 0 < boxDenom r x := by
  unfold boxDenom
  nlinarith only [hx, sq_nonneg (r - x 1), sq_nonneg (x 2)]

theorem boxDenom_eq (r : ℝ) (x : Point 2) :
    boxDenom r x = sqLength x - 2*r*x 1 + r^2 := by
  rw [box_sqLength, boxDenom]
  ring

/-- The common scale cancels before comparing the two columns.
The first column has a constant offset. -/
theorem box_kj_coordinates {x : Point 2} (hx : 2 < -(x 0)) (hr : 0 < r) :
    DoubleCone.k (Kelvin.inv (r⁻¹ • x)) 0 = 1 - 2*r*((r - x 1) / boxDenom r x) ∧
    DoubleCone.k (Kelvin.inv (r⁻¹ • x)) 1 = 2*r*(-(x 0) / boxDenom r x) := by
  have hq : 0 < sqLength x := by
    rw [box_sqLength]
    nlinarith only [hx, sq_nonneg (x 1), sq_nonneg (x 2)]
  have hd := boxDenom_pos hx r
  have hi : Kelvin.inv (r⁻¹ • x) = (r / sqLength x) • x := by
    rw [Kelvin.inv, radius_sq, sqLength_smul, smul_smul]
    congr 1
    field_simp
  have hs : radius ((r / sqLength x) • x) ^ 2 = r ^ 2 / sqLength x := by
    rw [radius_sq, sqLength_smul]
    field_simp
  have he : DoubleCone.euclideanDenom ((r / sqLength x) • x) = boxDenom r x / sqLength x := by
    rw [DoubleCone.euclideanDenom, hs, Pi.smul_apply, smul_eq_mul, boxDenom_eq]
    field_simp
  rw [hi, DoubleCone.k_apply, he, hs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  constructor
  · field_simp
    rw [boxDenom_eq]
    ring
  · field_simp

theorem box_kj_time (hY : Y ∈ box n) (hr : 0 < r) (hr' : r ≤ 1) :
    (∀ i, 0 < DoubleCone.k (Kelvin.inv (r⁻¹ • Y i)) 0) ∧
      StrictMono (fun i => DoubleCone.k (Kelvin.inv (r⁻¹ • Y i)) 0) := by
  have hd (i : Fin n) := boxDenom_pos (box_time hY i) r
  have he (i : Fin n) := (box_kj_coordinates (box_time hY i) hr).1
  constructor
  · intro i
    have hradius := hr'.trans_lt (box_radius hY i)
    have hs := (sq_lt_sq₀ hr.le (hr.le.trans hradius.le)).mpr hradius
    rw [radius_sq] at hs
    rw [he]
    have hi := hd i
    field_simp
    linarith only [boxDenom_eq r (Y i), hs]
  · intro i j hij
    have h := ((hY.2 i j hij).2 r ⟨hr.le,hr'⟩).1
    simp only [he]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left ((div_lt_div_iff₀ (hd j) (hd i)).mpr h)
      (mul_pos two_pos hr)) _

theorem box_kj_space (hY : Y ∈ box n) (hr : 0 < r) (hr' : r ≤ 1) :
    (∀ i, 0 < DoubleCone.k (Kelvin.inv (r⁻¹ • Y i)) 1) ∧
      StrictMono (fun i => DoubleCone.k (Kelvin.inv (r⁻¹ • Y i)) 1) := by
  have hd (i : Fin n) := boxDenom_pos (box_time hY i) r
  have he (i : Fin n) := (box_kj_coordinates (box_time hY i) hr).2
  constructor
  · intro i
    rw [he]
    exact mul_pos (mul_pos two_pos hr) (div_pos (two_pos.trans (box_time hY i)) (hd i))
  · intro i j hij
    have h := ((hY.2 i j hij).2 r ⟨hr.le,hr'⟩).2
    simp only [he]
    exact mul_lt_mul_of_pos_left ((div_lt_div_iff₀ (hd i) (hd j)).mpr h) (mul_pos two_pos hr)

theorem box_turn (hY : Y ∈ box n) (i j : Fin 3) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (fun k => planeTurn i j t (Y k)) ∈ box n := by
  have hc : ContinuousAt (fun t k => planeTurn i j t (Y k)) 0 := by
    apply continuousAt_pi.mpr
    intro k
    have hn : sqLength (planeNormal i j 0) ≠ 0 := by simp [planeNormal]
    have hp : Continuous (planeNormal i j) := by unfold planeNormal; fun_prop
    simp only [planeTurn, mirror_apply]
    unfold sqLength dotProduct at hn ⊢
    fun_prop (disch := exact hn)
  apply hc.eventually_mem
  apply (isOpen_box n).mem_nhds
  simpa only [planeTurn, planeNormal, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    sub_zero, mirror_twice] using hY

theorem box_shift (hY : Y ∈ box n) (i : Fin 3) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (fun k => Y k - t • axis i) ∈ box n := by
  have hc : ContinuousAt (fun t : ℝ => fun k => Y k - t • axis i) 0 := by fun_prop
  apply hc.eventually_mem
  apply (isOpen_box n).mem_nhds
  simpa only [zero_smul, sub_zero] using hY

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
