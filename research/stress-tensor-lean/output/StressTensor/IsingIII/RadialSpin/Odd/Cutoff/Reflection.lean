module

public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Rescale
public import UniqueCFT.Conformal.Radial.Cubic

/-! Radial symmetry of the cutoff gives the signs of coordinate
derivatives under axis mirrors and central reflection, also on a shell
of arbitrary center and radius. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Cutoff

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open UniqueCFT.Radial

variable {χ : RealTest} (h : Cutoff χ)

include h

theorem derivative (A : Point 2 →L[ℝ] Point 2) (ha : ∀ x, radius (A x) = radius x)
    (x v : Point 2) : fderiv ℝ χ (A x) (A v) = fderiv ℝ χ x v := by
  have he : χ ∘ A = χ := funext fun y => h.radial _ _ (ha y)
  have hd := (χ.hasFDerivAt (A x)).comp x A.hasFDerivAt
  rw [he] at hd
  exact congrArg (fun L : Point 2 →L[ℝ] ℝ => L v) hd.fderiv.symm

theorem derivative_mirror (w x v : Point 2) :
    fderiv ℝ χ ((mirror w).motion x) v = fderiv ℝ χ x ((mirror w).motion v) := by
  let A : Point 2 →L[ℝ] Point 2 := (householder w).toLin'.toContinuousLinearMap
  have he (y : Point 2) : A y = (mirror w).motion y := (mirror_motion w y).symm
  have hd := h.derivative A (fun y => by rw [he, mirror_radius]) x ((mirror w).motion v)
  rwa [he, he, mirror_twice] at hd

theorem partial_axis (i j : Fin 3) (x : Point 2) :
    partialTest i χ ((mirror (axis j)).motion x) =
      if i = j then -partialTest i χ x else partialTest i χ x := by
  have he : (mirror (axis j)).motion (axis i) = if i = j then -axis i else axis i := by
    funext k
    rw [mirror_axis, ite_apply]
    by_cases hk : k = i
    · subst k
      simp
    simp [axis_other (Ne.symm hk)]
  rw [Ward.partial_apply, Ward.partial_apply]
  change fderiv ℝ χ _ (axis i) = _
  rw [h.derivative_mirror, he]
  split <;> simp [axis]

theorem partial_neg (i : Fin 3) (x : Point 2) :
    partialTest i χ (-x) = -partialTest i χ x := by
  have hd := h.derivative (-ContinuousLinearMap.id ℝ (Point 2))
    (fun y => by simp [radius]) x (-(axis i))
  simpa only [neg_apply, ContinuousLinearMap.id_apply, neg_neg, map_neg, axis, Ward.partial_apply]
    using hd

variable {r : ℝ} (q : Point 2) (hr : 0 < r)

theorem rescale_partial_axis (i j : Fin 3) (x : Point 2) :
    partialTest i (rescale χ q r h.compact hr) (q + (mirror (axis j)).motion (x - q)) =
      if i = j then -partialTest i (rescale χ q r h.compact hr) x
      else partialTest i (rescale χ q r h.compact hr) x := by
  rw [rescale_partial, rescale_partial, add_sub_cancel_left, ← mirror_smul, h.partial_axis]
  split <;> simp

theorem rescale_partial_neg (i : Fin 3) (x : Point 2) :
    partialTest i (rescale χ q r h.compact hr) (q - (x - q)) =
      -partialTest i (rescale χ q r h.compact hr) x := by
  rw [rescale_partial, rescale_partial, sub_right_comm, sub_self, zero_sub,
    smul_neg, h.partial_neg, mul_neg]

end StressTensor.IsingIII.RadialSpin.Odd.Cutoff
