module

public import UniqueCFT.Lattice.Report.Arc.MarkedLeg
import Mathlib.Tactic.Ring

/-! The augmented marker estimate gives a common nilpotence
exponent for the two normalized steps in the one-leg identity.
Pure lower tensors suffice, even if the arc projection is not onto. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Rigidity.Arc Null TensorProduct
open scoped TensorProduct

variable {A B H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

set_option maxHeartbeats 700000 in
theorem Differential.marked_nil (D : Differential A B) (a : Base A)
    (C : Module.End A (Mark A H)) {b t : ℝ} (hb : b^3*t = 1)
    (hc : a.Small 1 (C - algebraMap ℝ A t • LinearMap.id)) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    (markedStep b C - 1)^a.order = 0 ∧
      (markedStep b (D.lowerMap C) - 1)^a.order = 0 := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let U := markedStep b C - 1
  let V := markedStep b (D.lowerMap C) - 1
  let p := D.projectTensor H
  have hu (x : Mark A H) : U x = b^3 • C x - x := rfl
  have hv (x : Mark B H) : V x = b^3 • D.lowerMap C x - x := rfl
  have hm (k : ℕ) (x : Mark A H) : (U^k) x ∈ a.layer (Mark A H) k := by
    induction k with
    | zero => rw [Base.layer_zero]; exact Submodule.mem_top
    | succ k ih =>
      have he := (a.layer (Mark A H) (k+1)).smul_mem (algebraMap ℝ A (b^3)) (hc.push ih)
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
        algebraMap_smul,algebraMap_smul,smul_sub,smul_smul,hb,one_smul] at he
      rw [pow_succ',mul_apply_eq_comp,hu]
      exact he
  have hA : U^a.order = 0 := by
    ext x
    simpa only [Base.layer_order,Submodule.mem_bot,zero_apply] using hm a.order x
  have hp (k : ℕ) (x : Mark A H) : (V^k) (p x) = p ((U^k) x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : p (C ((U^k) x)) = D.lowerMap C (p ((U^k) x)) := D.lower_apply C _
      rw [pow_succ',pow_succ' U,mul_apply_eq_comp,mul_apply_eq_comp,ih,hv,hu,
        map_sub,map_smul,he]
  have hs (k : ℕ) (c : B) (x : Mark B H) : (V^k) (c • x) = c • (V^k) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,hv,hv,map_smul,
        smul_sub,smul_comm (b^3) c]
  refine ⟨hA,?_⟩
  ext y
  change (V^a.order) y = 0
  induction y using TensorProduct.inductionOn with
  | tmul c z =>
    have he : p (1 ⊗ₜ[ℝ] z) = (1:B) ⊗ₜ[ℝ] z := by
      change D.project.toLinearMap.rTensor H ((1:A) ⊗ₜ[ℝ] z) = _
      rw [LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one]
    rw [tmul_eq_smul_one_tmul,hs,←he,hp,hA,zero_apply,map_zero,smul_zero]
  | add x y hx hy => rw [map_add,hx,hy,add_zero]

theorem Differential.marked_exp_nil (D : Differential A B) (a : Base A)
    (C : Module.End A (Mark A H)) {b : ℝ} (hb : 0 < b)
    (hc : a.Small 1 (C - algebraMap ℝ A (Real.exp (-Real.log b*3)) • LinearMap.id)) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    (markedStep b C - 1)^a.order = 0 ∧
      (markedStep b (D.lowerMap C) - 1)^a.order = 0 := by
  refine D.marked_nil a C ?_ hc
  rw [show -Real.log b*3 = -(3*Real.log b) by ring,Real.exp_neg,
    show (3:ℝ)*Real.log b = ↑(3:ℕ)*Real.log b by norm_num,
    Real.exp_natCast_mul,Real.exp_log hb,mul_inv_cancel₀ (pow_ne_zero _ hb.ne')]

end UniqueCFT.Report.Arc
end
