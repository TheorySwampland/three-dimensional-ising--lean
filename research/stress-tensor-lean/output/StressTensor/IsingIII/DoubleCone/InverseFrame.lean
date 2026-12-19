module

public import StressTensor.IsingIII.DoubleCone.Chart
public import StressTensor.IsingIII.DoubleCone.Differential.Derivative

/-! The two normalized differentials cancel, also on every matrix test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open scoped Topology ContDiff

open Filter

private theorem compose_frame {G J : Point 2 → Point 2} {z : Point 2} {P Q : Tensor} {a b : ℝ}
    (hG : HasFDerivAt G (a • P.toLin'.toContinuousLinearMap) z)
    (hJ : HasFDerivAt J (b • Q.toLin'.toContinuousLinearMap) (G z))
    (he : J ∘ G =ᶠ[𝓝 z] id) (hc : b * a = 1) : Q * P = 1 := by
  have hd := ((hJ.comp z hG).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id (𝕜 := ℝ) z)
  rw [Matrix.ext_iff_mulVec]
  intro v
  have hv := DFunLike.congr_fun hd v
  change b • Q.mulVec (a • P.mulVec v) = v at hv
  rw [mulVec_smul, smul_smul, hc, one_smul, mulVec_mulVec] at hv
  rw [one_mulVec, hv]

theorem LInv_g {x : Point 2} (hx : x ∈ cone) : LInv (g x) * L x = 1 :=
  compose_frame (deriv_g (d_pos hx)) (deriv_gInv (dInv_pos (g_mem hx)))
    (by filter_upwards [isOpen_cone.mem_nhds hx] with _ hu using gInv_g hu) (invScale_g hx)

theorem L_gInv {y : Point 2} (hy : y ∈ wedge) : L (gInv y) * LInv y = 1 :=
  compose_frame (deriv_gInv (dInv_pos hy)) (deriv_g (d_pos (gInv_mem hy)))
    (by filter_upwards [isOpen_wedge.mem_nhds hy] with _ hu using g_gInv hu) (scale_gInv hy)

theorem transform_back {x : Point 2} (hx : x ∈ cone) (A : Tensor) :
    transform (LInv (g x)) (transform (L x) A) = A := by
  rw [TwoPoint.transform_comp, LInv_g hx, TwoPoint.transform_id]

theorem transform_forward {y : Point 2} (hy : y ∈ wedge) (A : Tensor) :
    transform (L (gInv y)) (transform (LInv y) A) = A := by
  rw [TwoPoint.transform_comp, L_gInv hy, TwoPoint.transform_id]

end StressTensor.IsingIII.DoubleCone
end
