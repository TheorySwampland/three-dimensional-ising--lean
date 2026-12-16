module

public import UniqueCFT.Lattice.Report.Null.Translate
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise multiplication in the space of localized observations,
before and after extension to the coefficient algebra of an arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null TensorProduct
open scoped TensorProduct

variable {Y : Type}

private theorem product_estimate (p : ℕ) (f g : ↥(localized Y)) (z : Probe Y) :
    z.weight^p * |z.read (f.val*g.val)| ≤ 2*gauge p f*gauge p g := by
  have hf : 0 ≤ gauge p f := apply_nonneg _ _
  have hg : 0 ≤ gauge p g := apply_nonneg _ _
  cases z with
  | point x =>
    rw [Probe.weight,one_pow,one_mul,Probe.point_apply,Pi.mul_apply,abs_mul]
    exact mul_le_mul ((gauge_point p f x).trans (by linarith only [hf]))
      (gauge_point p g x) (abs_nonneg _) (by positivity)
  | variation m x y hxy =>
    rw [Probe.weight,Probe.variation_apply,Pi.mul_apply,Pi.mul_apply,
      show f.val x*g.val x-f.val y*g.val y =
        (f.val x-f.val y)*g.val x+(g.val x-g.val y)*f.val y by ring]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [mul_add,abs_mul,abs_mul,← mul_assoc,← mul_assoc ((1+(m:ℝ)) ^ p)]
    have h₁ := mul_le_mul (gauge_gap p f hxy) (gauge_point p g x) (abs_nonneg _) hf
    have h₂ := mul_le_mul (gauge_gap p g hxy) (gauge_point p f y) (abs_nonneg _) hg
    linarith only [h₁,h₂]

theorem localized_prod (f g : ↥(localized Y)) : f.val*g.val ∈ localized Y := by
  intro p
  have hf : 0 ≤ gauge p f := apply_nonneg _ _
  have hg : 0 ≤ gauge p g := apply_nonneg _ _
  exact ⟨_,by positivity,product_estimate p f g⟩

def prodReal (Y : Type) : ↥(localized Y) →ₗ[ℝ] Module.End ℝ ↥(localized Y) :=
  LinearMap.mk₂ ℝ (fun f g => ⟨f.val*g.val,localized_prod f g⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

@[simp] theorem prodReal_val (f g : ↥(localized Y)) : (prodReal Y f g).val = f.val*g.val := rfl

theorem gauge_prodReal (p : ℕ) (f g : ↥(localized Y)) :
    gauge p (prodReal Y f g) ≤ 2*gauge p f*gauge p g := by
  have hf : 0 ≤ gauge p f := apply_nonneg _ _
  have hg : 0 ≤ gauge p g := apply_nonneg _ _
  exact gauge_le _ _ (by positivity) (product_estimate p f g)

def prod (A Y : Type) [CommRing A] [Algebra ℝ A] :
    (A ⊗[ℝ] ↥(localized Y)) →ₗ[A] Module.End A (A ⊗[ℝ] ↥(localized Y)) :=
  ((LinearMap.baseChangeHom ℝ A _ _).comp (prodReal Y)).liftBaseChange A

variable {A : Type} [CommRing A] [Algebra ℝ A]

theorem prod_tmul (a b : A) (f g : ↥(localized Y)) :
    prod A Y (a ⊗ₜ[ℝ] f) (b ⊗ₜ[ℝ] g) = (a*b) ⊗ₜ[ℝ] prodReal Y f g := by
  rw [prod,LinearMap.liftBaseChange_tmul,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.baseChangeHom_apply,LinearMap.baseChange_tmul,TensorProduct.smul_tmul']
  rfl

@[simp] theorem eval_prod (x : Site → Y) (f g : A ⊗[ℝ] ↥(localized Y)) :
    eval x (prod A Y f g) = eval x f * eval x g := by
  induction f using TensorProduct.inductionOn with
  | tmul a f =>
    induction g using TensorProduct.inductionOn with
    | tmul b g =>
      rw [prod_tmul,eval_tmul,eval_tmul,eval_tmul,prodReal_val,Pi.mul_apply,
        mul_smul,smul_mul_assoc,mul_smul_comm]
    | add g h hg hh => rw [map_add,map_add,map_add,hg,hh,mul_add]
  | add f h hf hh => rw [map_add,LinearMap.add_apply,map_add,map_add,hf,hh,add_mul]

theorem prod_comm [FiniteDimensional ℝ A] (f g : A ⊗[ℝ] ↥(localized Y)) :
    prod A Y f g = prod A Y g f :=
  eval_ext (fun x => by rw [eval_prod,eval_prod,mul_comm])

theorem shift_prod [FiniteDimensional ℝ A] (i : Site) (f g : A ⊗[ℝ] ↥(localized Y)) :
    shiftA A Y i (prod A Y f g) = prod A Y (shiftA A Y i f) (shiftA A Y i g) :=
  eval_ext (fun x => by rw [shiftA_eval,eval_prod,eval_prod,shiftA_eval,shiftA_eval])

end UniqueCFT.Report.Arc
end
