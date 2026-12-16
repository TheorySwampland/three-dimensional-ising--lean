module

public import UniqueCFT.Conformal.Radial.Recode
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! The reduced inverse on local magnetic series. Adding the scalar
part makes the sphere inverse smoothing. We undo this correction on
the original series, so no pointwise bound for an unsmoothed shell
projection is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open MeasureTheory Filter

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {G : Space μ →L[ℝ] Space μ}

include hμ in
theorem inverse_smooth (ht : 0 < t)
    (hr : ∀ x, S hcf.1 t (G x) - exp (-t*d) • G x = x - component hcf.1 d x) :
    Smoothing (G + (exp (-t*d))⁻¹ • 1) := by
  have hs : Smoothing (S hcf.1 t) := by
    obtain ⟨C,hC,h⟩ := S_bound hμ hcf.1 ht
    exact ⟨C,hC.le,h⟩
  have hp : Smoothing (component hcf.1 d) := by
    obtain ⟨C,hC,h⟩ := mode_bound hμ hcf.1 d
    refine ⟨C,hC.le,fun w => (h _ (component_mode hμ hcf d w)).mono ?_⟩
    have hb := (component hcf.1 d).le_of_opNorm_le (component_bound hcf.1 d) w
    rw [one_mul] at hb
    exact mul_le_mul_of_nonneg_left hb hC.le
  have he : G + (exp (-t*d))⁻¹ • 1 =
      (exp (-t*d))⁻¹ • ((S hcf.1 t).comp G + component hcf.1 d) := by
    apply ContinuousLinearMap.ext
    intro x
    have h : S hcf.1 t (G x) + component hcf.1 d x = x + exp (-t*d) • G x :=
      sub_eq_sub_iff_add_eq_add.mp (hr x)
    rw [add_apply,smul_apply,one_apply_eq_self,smul_apply,add_apply,
      ContinuousLinearMap.comp_apply,h,smul_add,inv_smul_smul₀ (exp_pos _).ne',add_comm]
  rw [he]
  exact ((hs.comp G).add hp).smul (inv_pos.mpr (exp_pos _)).le

theorem reading_sum (hd : 0 ≤ d) (f : boundedSeries μ) :
    HasSum (fun j => coordinate hcf.1 d (packetRadius j) (f.val j))
      (reading hcf.1 d (sumSeries hμ hcf f)).val := by
  have hf := bounded_rapid f.property
  have hu := hf.weight d
  have hv := coordinate_series hμ hcf hd packetRadius_one hf.1 hu
  have he := (reading_spec hcf.1 d (sumSeries hμ hcf f)).unique hv
  have hs : Summable (fun j => coordinate hcf.1 d (packetRadius j) (f.val j)) :=
    hu.of_norm_bounded fun i => coordinate_le hcf.1 d (packetRadius_pos i) _
  rw [he]
  exact hs.hasSum

private theorem recode_adjusted (b : ℝ) (ha : Smoothing (G + b • 1))
    (f : boundedSeries μ) (i : ℕ) :
    shell hcf.1 (packetRadius i)
      (((recode hcf.1 ha - b • LinearMap.id : Module.End ℝ (boundedSeries μ)) f).val i) =
      G (shell hcf.1 (packetRadius i) (f.val i)) := by
  change shell hcf.1 (packetRadius i) ((recode hcf.1 ha f).val i - b • f.val i) = _
  rw [map_sub,map_smul,shell_recode,add_apply,smul_apply,one_apply_eq_self,add_sub_cancel_right]

theorem controlled_inverse (d : ℝ) (ht : 0 < t) :
    ∃ V : Module.End ℝ (boundedSeries μ), (∀ e : ℝ, ∀ f : boundedSeries μ,
      reading hcf.1 e (sumSeries hμ hcf (V f)) =
        (exp (-t*e) - exp (-t*d))⁻¹ • reading hcf.1 e (sumSeries hμ hcf f)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : boundedSeries μ, ∀ i : ℕ, ∀ B : ℝ, ‖f.val i‖ ≤ B →
        (∀ᵐ ω ∂μ.toMeasure, |f.val i ω| ≤ B) →
        ∀ᵐ ω ∂μ.toMeasure, |(V f).val i ω| ≤ C * B := by
  obtain ⟨G,_,hr,hz,_⟩ := reduced_inverse hμ hcf d ht
  let b := (exp (-t*d))⁻¹
  have ha : Smoothing (G+b • 1) := inverse_smooth hμ hcf ht hr
  let V : Module.End ℝ (boundedSeries μ) := recode hcf.1 ha - b • LinearMap.id
  refine ⟨V,fun e f => ?_,?_⟩
  case refine_2 =>
    obtain ⟨C,hC,h⟩ := ha
    refine ⟨C+|b|,add_nonneg hC (abs_nonneg _),fun f i B hx hb => ?_⟩
    have hh := onShell_bound hcf.1 h (packetRadius i) (f.val i)
    let z := onShell hcf.1 (G + b • 1) (packetRadius i) (f.val i)
    filter_upwards [hh,hb,Lp.coeFn_sub z (b • f.val i),Lp.coeFn_smul b (f.val i)]
      with ω hz hω he hs
    change |(z - b • f.val i) ω| ≤ _
    rw [he,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact hz.trans (mul_le_mul_of_nonneg_left ((shell_le hcf.1 _ _).trans hx) hC)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  apply Subtype.ext
  rcases lt_or_ge e 0 with he|he
  · exact (negative_level hμ hcf he (reading hcf.1 e _).property).trans
      (negative_level hμ hcf he ((exp (-t*e)-exp (-t*d))⁻¹ •
        reading hcf.1 e (sumSeries hμ hcf f)).property).symm
  refine (reading_sum hμ hcf he (V f)).unique ?_
  have hh := (reading_sum hμ hcf he f).const_smul ((exp (-t*e)-exp (-t*d))⁻¹)
  refine hh.congr_fun fun i => ?_
  unfold V
  rw [coordinate_apply,coordinate_apply,recode_adjusted hcf b ha,
    inverse_component hμ hcf ht hr hz,smul_comm]

theorem series_inverse (d : ℝ) (ht : 0 < t) :
    ∃ V : Module.End ℝ (boundedSeries μ), ∀ e : ℝ, ∀ f : boundedSeries μ,
      reading hcf.1 e (sumSeries hμ hcf (V f)) =
        (exp (-t*e) - exp (-t*d))⁻¹ • reading hcf.1 e (sumSeries hμ hcf f) := by
  obtain ⟨V,hV,_⟩ := controlled_inverse hμ hcf d ht
  exact ⟨V,hV⟩

end UniqueCFT.Radial
end
