module

public import UniqueCFT.Model.Report.Null.MarkAverage
public import UniqueCFT.Conformal.Radial.MarkSpacing
public import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At separated integer sites the field correlation is exactly the
primary value. Conditional reporting changes it by less than any
inverse power of the common mesh scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Report Report.Lift Report.Projection
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ A B : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A}
    (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {z : Rigidity.Profile.Grid (ι × Fin 3)} {x : Rigidity.Profile.Config ι} {b : ℕ}

open Rigidity.Profile (cell site placeGrid realPoint base_pos)

theorem unreported_product (u : ι → scalarLevel hμ hcf) (hz : 10 ≤ productWidth z) :
    (∫ X, ∏ j, located hμ (fun j => (u j).val.val) (placeGrid z) j X ∂μ.toMeasure) =
      primaryValue hμ hcf (realPoint z) u := by
  have hu : 0 < (Rigidity.Profile.separation ι).val (realPoint z) := by
    linarith only [product_far hz,Nat.cast_nonneg (α := ℝ) (productWidth z)]
  rw [←primaryProduct_eq hμ hcf u hu (product_radii hz)]
  simp only [primaryProduct,integralProduct,primaryState,place_apply,Real.log_one,neg_zero,
    move_zero,one_pow,inv_one,one_smul,located,mark_point]

theorem product_defect (u : ι → scalarLevel hμ hcf) {C : ι → ℝ}
    (hb : ∀ j, Essential (u j).val.val (C j)) (hp : ∀ j, 0 < C j)
    (hz : 10 ≤ productWidth z) :
    |primaryValue hμ hcf (realPoint z) u - sectionProduct hμ hcf h hL u z| ≤
      (Fintype.card ι : ℝ) * (∏ j, C j) *
        (3*Reach.budget (productWidth z / 2) (box (2*productWidth z)) (box (2*productWidth z))) := by
  rw [←unreported_product hμ hcf u hz,sectionProduct_eq]
  exact average_factor hμ h hL (u := fun j => (u j).val.val) hb hp hz
    (product_spaced hz) Finset.univ

theorem product_defect_zero (hb : 2 ≤ b) (hx : x ∈ (Rigidity.Profile.separation ι).region)
    (u : ι → scalarLevel hμ hcf) (d : ℕ) :
    Tendsto (fun j => ((b:ℝ)^j)^d *
      (primaryValue hμ hcf (realPoint (cell b j x)) u -
        sectionProduct hμ hcf h hL u (cell b j x))) atTop (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := mode_bound hμ hcf.1 3
  let C := fun j => M*‖(u j).val.val‖ + 1
  have hp (j) : 0 < C j := by unfold C; positivity
  have hu (j) : Essential (u j).val.val (C j) :=
    (hm _ (scalar_primary hμ hcf (u j)).mode).mono (le_add_of_nonneg_right zero_le_one)
  let D := 32 / (Rigidity.Profile.separation ι).val x
  have hc : 0 < D := div_pos (by norm_num) hx
  have ht := ((Null.defect_decay d).comp (product_width_limit hb hx)).const_mul
    (D^d*(Fintype.card ι : ℝ)*(∏ j, C j)*3)
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [product_width_scale hb hx,(product_width_limit hb hx).eventually
    (eventually_ge_atTop 10)] with j hj hw
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) hj d
  refine (mul_le_mul hh (product_defect hμ hcf h hL u hu hp hw) (abs_nonneg _)
    (pow_nonneg (le_trans (by positivity) hj) _)).trans_eq ?_
  simp only [Function.comp_apply,D,mul_pow]
  ring

end UniqueCFT.Radial.Mark
end
