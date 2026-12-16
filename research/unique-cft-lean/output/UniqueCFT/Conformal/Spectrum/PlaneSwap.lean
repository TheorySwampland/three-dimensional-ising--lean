module

public import UniqueCFT.Conformal.Diamond.NullFrame
public import UniqueCFT.Geometry.Pulse.Plane
public import UniqueCFT.Entropy.Transfer.GermField

/-! Null coordinates use vertical coordinate x₁ and horizontal coordinate
x₂. The sampling coordinates on the lattice plane are (x₁,x₂), in that
order. Swapping them matches the two complex labels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open UniqueCFT.Geometry Coupling

def planeSwap (z : ℂ) : ℂ := ⟨z.im,z.re⟩

@[simp] theorem planeSwap_swap (z : ℂ) : planeSwap (planeSwap z) = z := rfl

theorem planeSwap_isometry : Isometry planeSwap := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,planeSwap]
  ring

def swapPlane : ℂ ≃ᵢ ℂ where
  toFun := planeSwap
  invFun := planeSwap
  left_inv := planeSwap_swap
  right_inv := planeSwap_swap
  isometry_toFun := planeSwap_isometry

@[fun_prop] theorem continuous_planeSwap : Continuous planeSwap := planeSwap_isometry.continuous

theorem nullFrame_planeLift (z : ℂ) :
    Diamond.nullFrame (planeLift z) = Pulse.plane (planeSwap z) := by
  simp [Diamond.nullFrame,planeLift,Pulse.plane,Wedge.ofSpaceTime,planeSwap]

theorem nullFrame_symm_plane (z : ℂ) :
    Diamond.nullFrame.symm (Pulse.plane z) = planeLift (planeSwap z) := by
  rw [← planeSwap_swap z, ← nullFrame_planeLift,ContinuousLinearEquiv.symm_apply_apply,
    planeSwap_swap]

end UniqueCFT.GNS.Spectrum.Wick
end
