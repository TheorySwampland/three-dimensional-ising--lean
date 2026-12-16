module

public import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Ring

/-! Translation and positive dilation of arbitrary finite scalar
products. The transformations act on a common field sample before
the finite product is evaluated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)
open Rigidity.Profile (Config)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {ι : Type*} [Fintype ι]

theorem integralProduct_pull {φ : TemperedField → TemperedField}
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) (f : ι → Ambient μ) :
    integralProduct (fun i => pull hp (f i)) = integralProduct f := by
  have hm : AEStronglyMeasurable (fun ω => ∏ i, f i ω) μ.toMeasure :=
    Finset.univ.aestronglyMeasurable_fun_prod (f := fun i ω => f i ω)
      fun i _ => Lp.aestronglyMeasurable _
  have hmx27 : AEStronglyMeasurable (fun ω => ∏ i, f i ω) (μ.toMeasure.map φ) := by rw [hp.map_eq]; exact hm
  have he := integral_map hp.measurable.aemeasurable hmx27
  rw [hp.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => pull_ae hp (f i))] with ω hω
  exact Finset.prod_congr rfl fun i _ => hω i

theorem integralProduct_smul (b : ι → ℝ) (f : ι → Ambient μ) :
    integralProduct (fun i => b i • f i) = (∏ i, b i) * integralProduct f := by
  rw [integralProduct,integralProduct,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (b i) (f i))] with ω hω
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hω i

theorem state_scale (u : scalarLevel hμ hcf) (x : Point 2) (hr : 0 < r) (ht : 0 < t) :
    primaryState hμ hcf (t • x) u (t*r) =
      (t^3)⁻¹ • move hcf.1 (-log t) (primaryState hμ hcf x u r) := by
  rw [primaryState,primaryState,map_smul,smul_smul,mul_pow,mul_inv,
    place_apply,place_apply,move_shift,neg_neg,Real.exp_log ht,← move_add,
    Real.log_mul ht.ne' hr.ne',neg_add]

theorem primaryProduct_scale (x : Config ι) (u : ι → scalarLevel hμ hcf) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (ht : 0 < t) :
    primaryProduct hμ hcf (t • x) u (fun i => t*r i) =
      ((t^3)⁻¹)^Fintype.card ι * primaryProduct hμ hcf x u r := by
  let f := fun i => primaryState hμ hcf (Rigidity.Profile.place x i) (u i) (r i)
  let hp := sample_preserving hcf.1 (-log t)
  have he := integralProduct_smul (fun _ : ι => (t^3)⁻¹) (fun i => pull hp (f i))
  rw [integralProduct_pull,Finset.prod_const,Finset.card_univ] at he
  refine Eq.trans ?_ he
  exact congrArg integralProduct (funext fun i => state_scale hμ hcf (u i)
    (Rigidity.Profile.place x i) (hr i) ht)

def translated (x : Config ι) (v : Point 2) : Config ι := fun i => x i + v i.2

omit [Fintype ι] in
theorem translated_place (x : Config ι) (v : Point 2) (i : ι) :
    Rigidity.Profile.place (translated x v) i = Rigidity.Profile.place x i + v := rfl

theorem primaryProduct_translate (x : Config ι) (u : ι → scalarLevel hμ hcf) (r : ι → ℝ)
    (v : Point 2) : primaryProduct hμ hcf (translated x v) u r = primaryProduct hμ hcf x u r := by
  refine Eq.trans ?_ (integralProduct_pull (shift_preserving hμ v)
    (fun i => primaryState hμ hcf (Rigidity.Profile.place x i) (u i) (r i)))
  apply congrArg integralProduct
  funext i
  change primaryState hμ hcf _ _ _ = shiftLp hμ v (primaryState hμ hcf _ _ _)
  rw [primaryState,primaryState,place_apply,place_apply,map_smul,shiftLp_add,
    translated_place,add_comm _ v]

variable [DecidableEq ι] [Nontrivial ι]

theorem primaryValue_scale (x : Config ι) (u : ι → scalarLevel hμ hcf)
    (ht : 0 < t) (hx : x ∈ (Rigidity.Profile.separation ι).region) :
    primaryValue hμ hcf (t • x) u = ((t^3)⁻¹)^Fintype.card ι * primaryValue hμ hcf x u := by
  have hp : 0 < (Rigidity.Profile.separation ι).val x := hx
  rw [primaryValue,(Rigidity.Profile.separation ι).scale t ht x,mul_div_assoc]
  exact primaryProduct_scale hμ hcf x u (fun _ => (Rigidity.Profile.separation ι).val x/8) (fun _ => by positivity) ht

theorem translated_separation (x : Config ι) (v : Point 2) :
    (Rigidity.Profile.separation ι).val (translated x v) = (Rigidity.Profile.separation ι).val x := by
  apply le_antisymm
  · apply Rigidity.Profile.le_separation_iff.mpr
    intro i j h
    simpa only [translated_place,dist_add_right] using
      (Rigidity.Profile.le_separation_iff (x := translated x v)).mp le_rfl i j h
  · apply Rigidity.Profile.le_separation_iff.mpr
    intro i j h
    rw [translated_place,translated_place,dist_add_right]
    exact (Rigidity.Profile.le_separation_iff (x := x)).mp le_rfl i j h

theorem primaryValue_translate (x : Config ι) (u : ι → scalarLevel hμ hcf) (v : Point 2) :
    primaryValue hμ hcf (translated x v) u = primaryValue hμ hcf x u := by
  rw [primaryValue,translated_separation,primaryProduct_translate,primaryValue]

end UniqueCFT.Radial
end
