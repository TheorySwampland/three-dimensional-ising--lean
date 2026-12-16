module

public import UniqueCFT.Lattice.Report.Profile.ManyRemote
public import UniqueCFT.Lattice.Report.Profile.MarkedScheme
public import UniqueCFT.Analysis.Rigidity.Ward.RemoteLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! An exterior scalar insertion with a lattice power strictly above
four has vanishing remote flux in the continuum Ward identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open scoped TensorProduct Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {E A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup E] [Module ℝ E] [Module A E] [IsScalarTower ℝ A E]
    [FiniteDimensional ℝ E]
    {n : ℕ} {ℓ : Local A Y →ₗ[A] A} {J : E →ₗ[A] Local A Y} {C : E ≃ₗ[A] E}

local instance (priority := low) tailInputGroup : NormedAddCommGroup E := inducedGroup E
local instance (priority := low) tailInputSpace : NormedSpace ℝ E := inducedSpace E
local instance (priority := low) tailOutputGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := low) tailOutputSpace : NormedSpace ℝ A := inducedSpace A

theorem marked_tail_of_scheme
    (hs : Scheme (V := ContinuousMultilinearMap ℝ (fun _ : Option ι => E) A)
      n (separation (Option ι))
      (manyCoupling (fun _ => (C.restrictScalars ℝ).toContinuousLinearEquiv)
        (ContinuousLinearEquiv.refl ℝ A))
      (fun z => many (meanToMark ℓ) (markOutput A) (fun _ => J.restrictScalars ℝ) z))
    (hℓ : MeanContinuous ℓ) (ht : ∀ v, Far.Fourth ℓ (J v)) :
    Rigidity.Ward.TailKernel (markedKernel (Option ι) ℓ J C n) := by
  let _ := inducedComplete A
  intro v S hS hδ
  obtain ⟨c,R,K,hc,hK,hh⟩ := many_remote
    (V := fun _ : Option ι => E) hℓ (LinearMap.id : A →ₗ[ℝ] A) (fun _ => J.restrictScalars ℝ)
    (fun _ _ => markOutput_apply ℓ _) ht hs (by norm_num) hS hδ
  let B := ∏ i, ‖v i‖
  have hB : 0 ≤ B := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨c,R,K*B,hc,mul_nonneg hK hB,fun x hx z hz => ?_⟩
  have hu := hh x hx z hz
  refine ((ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right hu hB)).trans_eq ?_
  exact div_mul_eq_mul_div₀ _ _ _

end UniqueCFT.Report.Profile
end
