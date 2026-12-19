module

public import StressTensor.IsingIII.Collision.Mirror
public import UniqueCFT.Conformal.Kelvin.Test
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Factor the reflected angular contrast into a scalar coefficient and
a transverse component that vanishes on the axis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Profile

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff Topology
open UniqueCFT (radius_pos_of_ne)

variable {x : Space}

/-- Difference of the two images under inversion at the midpoint. -/
def vector (x : Space) : Point 2 :=
  UniqueCFT.Kelvin.inv (x 2 - x 0) - UniqueCFT.Kelvin.inv (x 3 - x 0)

def transverse (x : Space) : ℝ := x 1 0 * vector x 0 + x 1 1 * vector x 1

def amplitude (Δ C : ℝ) (x : Space) : ℝ :=
  (-(3 * Δ) / (8 * Real.pi * C)) * (-(3 * Δ) / (8 * Real.pi)) *
    (radius (x 2 - x 3) ^ (3 - 2 * Δ) / (radius (x 0 - x 2) ^ 3 * radius (x 0 - x 3) ^ 3)) *
    radius (x 1) ^ (1 - 2 * Δ) * (4 * (radius (vector x) ^ 2)⁻¹ * vector x 2 * x 1 2)

/-- The diagonal and transverse-transverse terms cancel under reflection. -/
theorem angular_eq (x : Space) :
    angular (x 0) (x 1) (x 2) (x 3) =
      4 * (radius (vector x) ^ 2)⁻¹ * vector x 2 * x 1 2 * transverse x := by
  change contract (Matrix.vecMulVec (x 1) (x 1) -
    Matrix.vecMulVec (reflect (x 1)) (reflect (x 1)))
    ((radius (vector x) ^ 2)⁻¹ • Matrix.vecMulVec (vector x) (vector x) -
      (1 / 3 : ℝ) • (1 : Tensor)) = _
  norm_num [contract, reflect, transverse, Matrix.vecMulVec_apply, Matrix.one_apply,
    Fin.sum_univ_three]
  ring

theorem profile_eq (Δ C : ℝ) : profile Δ C = fun x => amplitude Δ C x * transverse x := by
  funext x
  rw [profile, angular_eq, amplitude, ← mul_assoc]

theorem radius_smooth {u : Point 2} (hu : u ≠ 0) : ContDiffAt ℝ ∞ radius u := by
  have hs : ContDiffAt ℝ ∞ (fun y : Point 2 => ∑ i, y i ^ 2) u := by fun_prop
  exact hs.sqrt (Real.sqrt_pos.mp (radius_pos_of_ne u hu)).ne'

theorem vector_ne (hx : x ∈ region) : vector x ≠ 0 :=
  sub_ne_zero.mpr (UniqueCFT.Kelvin.inv_bijective.1.ne
    (fun he => hx.2.2.2 (sub_left_inj.mp he)))

theorem vector_smooth (hx : x ∈ region) : ContDiffAt ℝ ∞ vector x := by
  have h₂ : ContDiffAt ℝ ∞ (fun y : Space => y 2 - y 0) x := by fun_prop
  have h₃ : ContDiffAt ℝ ∞ (fun y : Space => y 3 - y 0) x := by fun_prop
  exact ((UniqueCFT.Kelvin.inv_smooth (sub_ne_zero.mpr hx.2.1.symm)).comp x h₂).sub
    ((UniqueCFT.Kelvin.inv_smooth (sub_ne_zero.mpr hx.2.2.1.symm)).comp x h₃)

theorem transverse_smooth (hx : x ∈ region) : ContDiffAt ℝ ∞ transverse x := by
  have hv := contDiffAt_pi.mp (vector_smooth hx)
  have hu (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : Space => y 1 i) x := by fun_prop
  exact ((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))

theorem amplitude_smooth (Δ C : ℝ) (hx : x ∈ region) : ContDiffAt ℝ ∞ (amplitude Δ C) x := by
  have hv := vector_smooth hx
  have hn := vector_ne hx
  obtain ⟨hu, h₂, h₃, h₂₃⟩ := hx
  have hr (f : Space → Point 2) (hf : ContDiffAt ℝ ∞ f x) (h : f x ≠ 0) :
      ContDiffAt ℝ ∞ (fun y => radius (f y)) x := (radius_smooth h).comp x hf
  have h₂' := hr (fun y => y 0 - y 2) (by fun_prop) (sub_ne_zero.mpr h₂)
  have h₃' := hr (fun y => y 0 - y 3) (by fun_prop) (sub_ne_zero.mpr h₃)
  have h₂₃' := hr (fun y => y 2 - y 3) (by fun_prop) (sub_ne_zero.mpr h₂₃)
  have hw := (h₂₃'.rpow_const_of_ne (p := 3 - 2 * Δ)
    (radius_pos_of_ne _ (sub_ne_zero.mpr h₂₃)).ne').div ((h₂'.pow 3).mul (h₃'.pow 3))
      (mul_ne_zero (pow_ne_zero _ (radius_pos_of_ne _ (sub_ne_zero.mpr h₂)).ne')
        (pow_ne_zero _ (radius_pos_of_ne _ (sub_ne_zero.mpr h₃)).ne'))
  have hu' := (hr (fun y => y 1) (by fun_prop) hu).rpow_const_of_ne
    (p := 1 - 2 * Δ) (radius_pos_of_ne _ hu).ne'
  have hi := ((hr vector hv hn).pow 2).inv (pow_ne_zero _ (radius_pos_of_ne _ hn).ne')
  have ht : ContDiffAt ℝ ∞ (fun y : Space => y 1 2) x := by fun_prop
  exact ((contDiffAt_const.mul hw).mul hu').mul
    (((contDiffAt_const.mul hi).mul (contDiffAt_pi.mp hv 2)).mul ht)

theorem smooth (Δ C : ℝ) {x : Space} (hx : x ∈ region) : ContDiffAt ℝ ∞ (profile Δ C) x := by
  rw [profile_eq]
  exact (amplitude_smooth Δ C hx).mul (transverse_smooth hx)

end StressTensor.IsingIII.Collision.Profile
end
