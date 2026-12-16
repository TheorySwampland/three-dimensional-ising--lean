module

public import UniqueCFT.Selection.PotentialPartial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Recover almost-everywhere coordinate derivatives from finite
increments along an interval. The primitive identity is required
only on the closed square. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem uniformLabel.interval (hab : a < b) (hg : Integrable g (uniformLabel a b)) :
    IntervalIntegrable g volume a b := by
  rw [uniformLabel,integrable_inv_smul_measure (ENNReal.ofReal_pos.mpr
    (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top] at hg
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
  exact (show IntegrableOn g (Icc a b) volume from hg).mono_set Ioc_subset_Icc_self

theorem uniformLabel.primitive (hab : a < b) (hg : Integrable g (uniformLabel a b))
    (he : ∀ x ∈ Icc a b, f x - f a = ∫ s in Ioc a x, g s) :
    AbsolutelyContinuousOnInterval f a b ∧ ∀ᵐ x ∂uniformLabel a b, g x = deriv f x := by
  have hi := uniformLabel.interval hab hg
  have hu : a ∈ uIcc a b := by simp
  let G (x : ℝ) := ∫ s in a..x, g s
  have hc : LipschitzOnWith 0 (fun _ => f a) (uIcc a b) := by
    intro x _ y _
    simp
  have ha := (hi.absolutelyContinuousOnInterval_intervalIntegral hu).add
    hc.absolutelyContinuousOnInterval
  have hx : EqOn (fun x => G x + f a) f (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro x h
    dsimp only [G]
    rw [intervalIntegral.integral_of_le h.1,←he x h,sub_add_cancel]
  refine ⟨ha.congr hx,?_⟩
  rw [uniformLabel.ae_iff]
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    uniformLabel.ae_iff.mp (uniformLabel.interior a b)] with x hd hi'
  have hh : uIcc a b ∈ 𝓝 x := by
    rw [uIcc_of_le hab.le]
    exact Icc_mem_nhds hi'.1 hi'.2
  have hd' : HasDerivAt G (g x) x := hd (mem_of_mem_nhds hh) a hu
  exact ((hd'.add_const (f a)).congr_of_eventuallyEq
    ((eventually_mem_set.mpr hh).mono fun y hy => (hx hy).symm)).deriv.symm

theorem RadiusDerivatives.of_primitive {A G H : ℝ × ℝ → ℝ} (hab : a < b)
    (hg : Integrable G (labelSquare a b)) (hh : Integrable H (labelSquare a b))
    (hc : ∀ y ∈ Icc a b, ∀ x ∈ Icc a b,
      A (x,y) - A (a,y) = ∫ u in Ioc a x, G (u,y))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      A (x,y) - A (x,a) = ∫ u in Ioc a y, H (x,u)) :
    RadiusDerivatives A G H a b := by
  have := uniformLabel.probability hab
  refine ⟨hg,hh,?_,?_⟩
  · filter_upwards [uniformLabel.support a b,hg.prod_left_ae] with y hy h
    exact uniformLabel.primitive hab h (hc y hy)
  filter_upwards [uniformLabel.support a b,hh.prod_right_ae] with x hx h
  exact uniformLabel.primitive hab h (hd x hx)

end UniqueCFT.Selection
end
