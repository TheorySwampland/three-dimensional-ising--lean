module

public import UniqueCFT.Model.CenterDisk
public import UniqueCFT.Conformal.Modular.Locality.Commute
public import UniqueCFT.Conformal.Spectrum.Separate
public import UniqueCFT.Conformal.Domain.PlaneCylinder
import Mathlib.Tactic.NormNum

/-!
# Spacelike locality of the full magnetic plane record

The actual lattice limit supplies the bilateral Euclidean insertion.
Changing the projection direction proves commutation with all bounded
readings in a sufficiently thin spacelike cylinder. The magnetic field
and net-generation arguments remove the cylinder and buffer restrictions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy.Planar Spectrum UniqueCFT.Modular.Bisognano Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem plane_locality : PlaneCommutation hμ hR := by
  apply Completion.PlaneLocal.of_ball (physicalPlane_generated hμ hR) 15 (by norm_num)
  intro o b r T U hr ht hd ho hu
  let D := canonical (ν := ν) hμ
  rw [physicalPlane,magneticPlane_eq hμ hR D,Function.comp_apply,
    show Wick.planeSwap ⁻¹' ball o r = ball (Wick.planeSwap o) r from
      Wick.swapPlane.preimage_ball o r,D.openNet_eq isOpen_ball]
  apply Wick.localAlg_commutant hμ hR _ b hr ht U ho hu
  intro t hT M hM X hX
  let J := (Wick.identification hμ hR).symm
  have hB := (mem_represent J).mp hX
  have hp : |t| + 15*r < dist (Wick.planeSwap b) (Wick.planeSwap o) := by
    rw [Wick.planeSwap_isometry.dist_eq,dist_eq_norm]
    exact (add_lt_add_left hT (15*r)).trans hd
  have he := Wick.Locality.commutes_reading hμ hR D hr hp hB hM
  have hX' : Wick.Locality.onSpace hμ hR (J.conjStarAlgEquiv.symm X) = X :=
    J.conjStarAlgEquiv.apply_symm_apply X
  rw [hX'] at he
  exact he

/-- Identifying the complete plane, without an extra local-commutation hypothesis. -/
theorem reconstructed_plane :
    Entropy.Pulse.planeNet (completedGround hμ hR).net = physicalPlane hμ hR :=
  completedPlane_eq hμ hR (plane_locality hμ hR)

/-- The centered double cone is the actual disk algebra at every radius. -/
theorem reconstructed_disk (D : Records μ) (r : ℝ) :
    Diamond.Future.completed hμ hR (-r) (2*r) = Wick.planeReading hμ hR D (ball 0 r) :=
  center_disk hμ hR (plane_locality hμ hR) D r

end UniqueCFT.GNS
end
