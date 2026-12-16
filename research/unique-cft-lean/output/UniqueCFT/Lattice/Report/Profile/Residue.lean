module

public import UniqueCFT.Lattice.Report.Profile.Pair
public import UniqueCFT.Lattice.Report.Arc.Far.BundleDerivative
public import UniqueCFT.Analysis.Rigidity.Profile.Grid
import Mathlib.Tactic.Ring

/-! The residual multiplier is a scalar. Removing the block evolution
in each marked slot therefore produces the familiar power of the mesh
in front of a correlation on the original table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open MeasureTheory QFTModel.Ising3D Null TensorProduct Rigidity.Profile
open scoped TensorProduct Classical

variable {A V Y : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module ℝ V]
    {b : Base A} {n : ℕ} {C : (A ⊗[ℝ] V) ≃ₗ[A] (A ⊗[ℝ] V)}
    (hn : 0 < n)
    (hC : ∀ y, coefficient b.residue.toLinearMap (C y) =
      Real.exp (-Real.log (n:ℝ) * 3) • coefficient b.residue.toLinearMap y)

include hn hC

theorem inverse_residue (j : ℕ) (y : A ⊗[ℝ] V) :
    coefficient b.residue.toLinearMap ((C.symm.toLinearMap^j) y) =
      ((n:ℝ)^j)^3 • coefficient b.residue.toLinearMap y := by
  have hu (x : A ⊗[ℝ] V) : coefficient b.residue.toLinearMap (C.symm x) =
      (n:ℝ)^3 • coefficient b.residue.toLinearMap x := by
    have he := hC (C.symm x)
    rw [C.apply_symm_apply,neg_mul,Real.exp_neg,mul_comm,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.exp_natCast_mul,Real.exp_log (by positivity : 0 < (n:ℝ))] at he
    rw [he,smul_inv_smul₀ (by positivity : (n:ℝ)^3 ≠ 0)]
  induction j with
  | zero => rw [pow_zero,one_apply_eq_self,pow_zero,one_pow,one_smul]
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,LinearEquiv.coe_coe,hu,ih,smul_smul,
      pow_succ' (n:ℝ) j,mul_pow]

variable [MeasurableSpace Y] {m : Measure (Site → Y)}
    {ℓ : Arc.Local A Y →ₗ[A] A} {J : A ⊗[ℝ] V →ₗ[A] Arc.Local A Y}
    {U : V →ₗ[ℝ] ↥(localized Y)}
    (hℓ : ∀ F, b.residue (ℓ F) =
      ∫ x, (coefficient b.residue.toLinearMap F).val x ∂m)
    (hJ : ∀ y, coefficient b.residue.toLinearMap (J y) = U (coefficient b.residue.toLinearMap y))

omit [MeasurableSpace Y] in
include hJ in
theorem slot_residue (j : ℕ) (u : A ⊗[ℝ] V) (x : Site → Y) :
    b.residue (eval x (J ((C.symm.toLinearMap^j) u))) =
      ((n:ℝ)^j)^3 * (U (coefficient b.residue.toLinearMap u)).val x := by
  rw [← AlgHom.toLinearMap_apply,eval_coefficient,hJ,inverse_residue hn hC,map_smul]
  rfl

include hJ hℓ in
theorem pairSample_residue (p : Point (Fin 3)) (j : ℕ) (u v : A ⊗[ℝ] V) :
    b.residue (pairSample ℓ J C n p j u v) =
      ((n:ℝ)^j)^6 * ∫ x, (U (coefficient b.residue.toLinearMap u)).val x *
        (U (coefficient b.residue.toLinearMap v)).val (Projection.shift (cell n j p) x) ∂m := by
  rw [pairSample_apply,hℓ,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rw [←eval_coefficient,AlgHom.toLinearMap_apply,Arc.eval_prod,shiftA_eval,map_mul,
    slot_residue hn hC hJ,slot_residue hn hC hJ]
  ring

include hJ hℓ in
theorem bundle_residue {ι : Type*} [Fintype ι] (x : Grid (ι × Fin 3)) (j : ℕ)
    (u : ι → A ⊗[ℝ] V) :
    b.residue (ℓ (Arc.Far.bundle (fun i => shiftA A Y (placeGrid x i)
      (J ((C.symm.toLinearMap^j) (u i)))))) =
      ((n:ℝ)^j)^(3*Fintype.card ι) * ∫ y, ∏ i,
        (U (coefficient b.residue.toLinearMap (u i))).val (Projection.shift (placeGrid x i) y) ∂m := by
  rw [hℓ,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [← eval_coefficient,AlgHom.toLinearMap_apply,Arc.Far.eval_bundle,shiftA_eval,
    map_prod,slot_residue hn hC hJ,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,pow_mul]

end UniqueCFT.Report.Profile
end
