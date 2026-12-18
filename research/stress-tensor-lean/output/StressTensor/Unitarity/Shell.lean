module

public import StressTensor.Unitarity.Pair
public import StressTensor.Native.Remote
public import StressTensor.Primary.Frame.Unique
import StressTensor.TwoPoint.Geometry

/-! Polarized pairings of disjoint cubic representatives. The two
responses can be different, with no simplicity assumption on the
space of shear states. -/

@[expose] public section
noncomputable section
namespace StressTensor

open QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (shiftLp)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {r s : ℝ} {x y : Point 2}

namespace Unitarity

open Shear

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem reflected_mixed_pair (u v : prim hμ hcf.1 3)
    (hu : Sector hμ u.val) (hv : Sector hμ v.val) (w : Point 2)
    (A B : Tensor) (hA : A.IsSymm) (hAT : A.trace = 0) (hB : B.IsSymm) (hBT : B.trace = 0) :
    ⟪contractTensor hμ hcf u A,reflect hμ w (contractTensor hμ hcf v B)⟫ =
      2 * ⟪u,v⟫ * contract A (transform (inversionMatrix w) B) := by
  have H : householder w = inversionMatrix w := by
    rw [inversionMatrix, UniqueCFT.radius_sq, householder]
  rw [← Primary.Frame.contract_reflect hμ hcf v hv, ← H]
  exact contractTensor_mixed_pair hμ hcf u v hu hv A _ hA hAT (TwoPoint.transform_symm _ hB)
    ((TwoPoint.transform_trace (householder_orthogonal _) _).trans hBT)

theorem shell_mixed_pair (u v : prim hμ hcf.1 3)
    (hu : Sector hμ u.val) (hv : Sector hμ v.val)
    (A B : Tensor) (hA : A.IsSymm) (hAT : A.trace = 0) (hB : B.IsSymm) (hBT : B.trace = 0)
    (hr : 0 < r) (hs : 0 < s) (hd : r + s ≤ dist y x) :
    ⟪shiftLp hμ x (cube r (profile hcf.1 (contractTensor hμ hcf u A) r)),
      shiftLp hμ y (cube s (profile hcf.1 (contractTensor hμ hcf v B) s))⟫ =
      2 * ⟪u,v⟫ * contract A (transform (inversionMatrix (y-x)) B) / radius (y-x)^6 := by
  rw [Native.cube_primary_pair hμ hcf (contractTensor_primary hμ hcf u A)
    (contractTensor_primary hμ hcf v B) hr hs hd,
    reflected_mixed_pair hμ hcf u v hu hv _ A B hA hAT hB hBT]

end Unitarity

namespace Native.Response

open Unitarity

variable {hμ : IsSubsequentialScalingLimit ν p a μ} (hcf : IsConformalField μ Δ)
    (P Q : Response hμ hcf.1)

theorem W_contract (A : Tensor) (hAT : A.trace = 0) :
    P.W A = contractTensor hμ hcf ⟨P.W face,P.face_primary hcf⟩ A :=
  Primary.Frame.eq_on_traceless hμ hcf ⟨P.W face,P.face_primary hcf⟩ P.W_sector P.W
    P.W_mirror P.W_symmetric rfl A hAT

theorem stress_mixed_pair (V U : Point 2 → ℝ → Ambient μ)
    (A B : Tensor) (hA : A.IsSymm) (hAT : A.trace = 0) (hB : B.IsSymm) (hBT : B.trace = 0)
    (hr : 0 < r) (hs : 0 < s) (hd : r + s ≤ dist y x) :
    ⟪(P.data V).stress x r A,(Q.data U).stress y s B⟫ =
      2 * ⟪P.W face,Q.W face⟫ * contract A (transform (inversionMatrix (y-x)) B) /
        radius (y-x)^6 := by
  rw [P.stress_image, Q.stress_image, P.W_contract hcf A hAT, Q.W_contract hcf B hBT]
  exact shell_mixed_pair hμ hcf _ _ P.W_sector Q.W_sector A B hA hAT hB hBT hr hs hd

theorem stress_pair (V : Point 2 → ℝ → Ambient μ)
    (A B : Tensor) (hA : A.IsSymm) (hAT : A.trace = 0) (hB : B.IsSymm) (hBT : B.trace = 0)
    (hr : 0 < r) (hs : 0 < s) (hd : r + s ≤ dist y x) :
    ⟪(P.data V).stress x r A,(P.data V).stress y s B⟫ =
      2 * ‖P.W face‖^2 * contract A (transform (inversionMatrix (y-x)) B) /
        radius (y-x)^6 := by
  rw [P.stress_mixed_pair hcf P V V A B hA hAT hB hBT hr hs hd, real_inner_self_eq_norm_sq]

end Native.Response
end StressTensor
end
