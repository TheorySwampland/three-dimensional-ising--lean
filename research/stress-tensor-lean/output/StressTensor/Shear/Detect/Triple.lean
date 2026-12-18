module

public import StressTensor.Primary.Frame
public import StressTensor.TwoPoint.Geometry
import Mathlib.Tactic.FinCases

/-!
A concrete product of three reflections in three dimensions, allowing
the zero normal for an identity factor.  This connects the mirror law
of the native response with the full rigid-motion Ward measurement.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open Matrix UniqueCFT.Radial QFTInfra.Foundation StressTensor.Primary.Frame
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq)

theorem triple {Q : Tensor} (hQ : Q.transpose * Q = 1) :
    ∃ u v w : Point 2, Q = householder w * (householder v * householder u) := by
  have hd (x y : Point 2) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hQ,
      Matrix.one_mulVec]
  have h₀ (i : Fin 3) : radius (Q *ᵥ axis i) = 1 :=
    (TwoPoint.radius_mulVec hQ _).trans (radius_axis _)
  have h01 : axis 0 ⬝ᵥ axis 1 = 0 := by rw [axis_dot,axis_other (by decide)]
  obtain ⟨u,v,hu,hv⟩ := two_mirrors (radius_axis 0) (radius_axis 1) h01
    (h₀ 0) (h₀ 1) ((hd _ _).trans h01)
  let T := fun x => (mirror v).motion ((mirror u).motion x)
  let w := T (axis 2) - Q *ᵥ axis 2
  have he (i : Fin 3) (hi : T (axis i) = Q *ᵥ axis i) :
      (mirror w).motion (T (axis i)) = Q *ᵥ axis i := by
    have hz : T (axis i) ⬝ᵥ w = 0 := by
      unfold w
      rw [dotProduct_sub,hi,hd,← hi]
      unfold T
      rw [mirror_dot,mirror_dot,sub_self]
    rw [mirror_apply,hz,mul_zero,zero_div,zero_smul,sub_zero,hi]
  have hall (i : Fin 3) : (mirror w).motion (T (axis i)) = Q *ᵥ axis i := by
    fin_cases i
    · exact he 0 hu
    · exact he 1 hv
    · apply mirror_compare
      rw [← radius_sq,← radius_sq,h₀]
      simp only [T,mirror_radius,radius_axis]
  refine ⟨u,v,w,?_⟩
  ext i j
  have ht := hall j
  simp only [T,mirror_motion,Matrix.mulVec_mulVec,axis,Matrix.mulVec_single_one] at ht
  exact congrFun ht.symm i

end StressTensor.Shear.Detect
