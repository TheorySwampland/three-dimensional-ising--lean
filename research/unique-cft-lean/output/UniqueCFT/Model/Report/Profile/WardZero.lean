module

public import UniqueCFT.Conformal.Radial.MarkPull
public import UniqueCFT.Lattice.Report.Profile.WardFor
public import UniqueCFT.Lattice.Report.Null.Coefficient

/-! At order zero the residue identifies the coefficient algebra
with the reals. Pull the primary Ward equation through this
identification, retaining every input slot. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null
open Rigidity.Ward (Joint WardLaw generator generator_identity)
open Rigidity.Arc (inducedGroup inducedSpace)
open _root_.UniqueCFT.Radial (scalarLevel primaryValue)
open _root_.UniqueCFT.Radial.Mark (ward_pull)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

theorem ward_zero (b : Base A)
    (K : Rigidity.Ward.Kernel ι (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) A)
    (U : Module.End A (A ⊗[ℝ] ↥(scalarLevel hμ hcf))) (t : ℝ)
    (hb : ∀ a : A, algebraMap ℝ A (b.residue a) = a)
    (hu : (U-1)^1 = 0)
    (hr : ∀ x ∈ (Rigidity.Profile.separation ι).region, ∀ u, b.residue (K x u) =
      primaryValue hμ hcf x (coefficient b.residue.toLinearMap ∘ u))
    (hd : let _ := inducedGroup (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
          let _ := inducedSpace (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
          let _ := inducedGroup A
          let _ := inducedSpace A
          ∀ x ∈ (Rigidity.Profile.separation ι).region, Joint K x) :
    WardFor t 1 U K := by
  let E := A ⊗[ℝ] ↥(scalarLevel hμ hcf)
  let _ := inducedGroup E
  let _ := inducedSpace E
  let _ := inducedGroup A
  let _ := inducedSpace A
  have he : (U.restrictScalars ℝ).toContinuousLinearMap = (1 : E →L[ℝ] E) := by
    rw [pow_one,sub_eq_zero] at hu
    rw [hu]
    rfl
  change WardLaw (generator t 1 (U.restrictScalars ℝ).toContinuousLinearMap) K
  rw [he,generator_identity]
  exact ward_pull hμ hcf b.residue.toLinearMap.toContinuousLinearMap
    (Algebra.linearMap ℝ A).toContinuousLinearMap hb
    (coefficient b.residue.toLinearMap) (fun u => (1:A) ⊗ₜ[ℝ] u)
    (fun u => by rw [coefficient_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]) hr hd

end UniqueCFT.Report.Profile
end
