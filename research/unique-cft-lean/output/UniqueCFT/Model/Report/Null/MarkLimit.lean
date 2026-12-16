module

public import UniqueCFT.Model.Report.Null.MarkReport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At two distinct physical points, the observation error still
tends to zero after multiplication by the sixth power of the common
scale. The normalized posterior kernel therefore has the same limit
as its unit-radius magnetic representatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter
open Report Report.Lift
open Rigidity.Profile (cell field field_eq_of_tendsto)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ A B : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {u v : Space μ} {x : Points} {b : ℕ}

include h

theorem defect_zero (hA : 0 < A) (hB : 0 < B) (hu : Essential u A) (hv : Essential v B)
    (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) :
    Tendsto (fun j => scaled b (raw hμ u v) j (cell b j x) -
      scaled b (reported μ hL u v) j (cell b j x)) atTop (𝓝 0) := by
  let c := 32 / gap x
  have ht := ((Null.defect_decay 6).comp (width_limit hb hx)).const_mul (c^6*A*B*3)
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [width_scale hb hx,(width_limit hb hx).eventually
    (eventually_ge_atTop 10)] with j hj hw
  rw [scaled,scaled,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  have hc := pow_le_pow_left₀ (by positivity) hj 6
  refine (mul_le_mul hc (reported_defect hμ h hL hw hA hB hu hv) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  simp only [Function.comp_apply,c,mul_pow]
  ring

theorem reported_limit (hu : Primary hμ hcf.1 3 u) (hv : Mode hcf.1 3 v)
    (he : Even hμ v) (hc : CubicInvariant hμ v) (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) :
    Tendsto (fun j => scaled b (reported μ hL u v) j (cell b j x)) atTop
      (𝓝 (value u v x)) := by
  obtain ⟨M,hM,hm⟩ := mode_bound hμ hcf.1 3
  have hu' : Essential u (M*‖u‖+1) := (hm u hu.mode).mono (le_add_of_nonneg_right zero_le_one)
  have hv' : Essential v (M*‖v‖+1) := (hm v hv).mono (le_add_of_nonneg_right zero_le_one)
  have hd := defect_zero hμ h hL (by positivity) (by positivity) hu' hv' hb hx
  have hh := (raw_limit hμ hcf hu hv he hc hb hx).sub hd
  rw [sub_zero] at hh
  exact hh.congr fun j => sub_sub_cancel _ _

theorem reported_kernel (hu : Primary hμ hcf.1 3 u) (hv : Mode hcf.1 3 v)
    (he : Even hμ v) (hc : CubicInvariant hμ v) (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) :
    field b (scaled b (reported μ hL u v)) [] x = value u v x :=
  field_eq_of_tendsto (reported_limit hμ hcf h hL hu hv he hc hb hx)

end UniqueCFT.Radial.Mark
end
