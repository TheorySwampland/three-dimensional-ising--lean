module

public import UniqueCFT.Conformal.Spectrum.PlaneSwap
public import UniqueCFT.Conformal.Spectrum.Actual
public import UniqueCFT.Lattice.Planar.Physical

/-! The coordinate interchange on the plane is induced by an orthogonal
transformation of the whole Euclidean field. It acts on multiplication
and resampling alike, and preserves the vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Set Entropy.Planar Coupling
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry

def swapRigid : Rigid where
  Q := !![1,0,0; 0,0,1; 0,1,0]
  orthogonal := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_succ]
  shift := 0

theorem swapRigid_lift (z : ℂ) :
    swapRigid.motion (planeLift z) = planeLift (swapPlane.toHomeomorph z) := by
  rw [Rigid.motion_apply]
  change swapRigid.Q.mulVec (planeLift z) + 0 = planeLift (planeSwap z)
  funext i
  fin_cases i <;> simp [swapRigid,planeLift,planeSwap]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

include hμ in
theorem swapTransport : Transport globalGerm μ.toMeasure swapRigid.sample := by
  have hg := swapRigid.germ swapPlane.toHomeomorph swapRigid_lift univ
  rw [preimage_univ] at hg
  exact ⟨swapRigid.preserving hμ,hg.1,hg.2⟩

def orientedPlane : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] space R :=
  (swapTransport hμ).motion.trans (identification hμ hR).symm

theorem orientedPlane_vacuum :
    orientedPlane hμ hR (Entropy.Planar.vacuum globalGerm μ.toMeasure) = GNS.vacuum R := by
  rw [orientedPlane,LinearIsometryEquiv.trans_apply,Transport.vacuum_fixed,
    ← identification_vacuum hμ hR,LinearIsometryEquiv.symm_apply_apply]

theorem swap_net (D : Records μ) (A : Set ℂ) :
    D.openNet (planeSwap ⁻¹' A) =
      Wedge.conjugate (swapTransport hμ).motion (D.openNet A) := by
  change D.net (interior (swapPlane.toHomeomorph ⁻¹' A)) = _
  rw [← Homeomorph.preimage_interior]
  exact D.conjugate_net (D.joined (D.split (ν := ν) hμ)) (swapTransport hμ)
    (f := swapPlane.toHomeomorph) (swapRigid.germ _ swapRigid_lift)
    planeSwap_isometry.lipschitzWith planeSwap_isometry.lipschitzWith _

theorem orientedPlane_net (D : Records μ) (A : Set ℂ) :
    represent (identification hμ hR).symm (D.openNet (planeSwap ⁻¹' A)) =
      represent (orientedPlane hμ hR) (D.openNet A) := by
  rw [swap_net (ν := ν) hμ,orientedPlane,← represent_trans]
  rfl

end UniqueCFT.GNS.Spectrum.Wick
end
