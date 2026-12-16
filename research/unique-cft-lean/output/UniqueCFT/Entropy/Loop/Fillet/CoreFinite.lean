module

public import UniqueCFT.Entropy.Loop.Fillet.Core
import UniqueCFT.Entropy.Repair.Parameter
import Mathlib.Tactic.Linarith

/-! Uniformly bounded finite-window observations on a fixed
horizontal interval. Keep the cutoff in the same coordinates as
the moving graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory Filter TwoSided

def cutFlux (S : Finset Site → ℝ) (f V : ℝ → ℝ → ℝ) (C : Set ℂ) (p : ℝ × ℝ) :=
  V p.1 p.2 * edgeCost S C f p.1 p.2

namespace Path

variable {S : Finset Site → ℝ} {f V : ℝ → ℝ → ℝ} {a b l M L T : ℝ} {C : Set ℂ}

theorem measurable_cutFlux (h : Path f a b) (S : Finset Site → ℝ)
    (hv : Measurable (Function.uncurry V)) (hc : Window C) :
    Measurable (cutFlux S f V C) := by
  let D := fun p : ℝ × ℝ => under f p.1
  let z := fun p : ℝ × ℝ => Complex.mk p.2 (f p.1 p.2)
  have hd : MeasurableSet {p : (ℝ × ℝ) × ℂ | p.2 ∈ D p.1} :=
    measurableSet_lt (Complex.measurable_im.comp measurable_snd)
      (h.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        (Complex.measurable_re.comp measurable_snd)))
  have hz : Measurable z :=
    Complex.measurableEquivRealProd.symm.measurable.comp (measurable_snd.prodMk h.measurable)
  exact hv.mul (((Repair.measurable_pressure_family S (A := fun p => D p ∩ C)
    (fun p => clip_window hc (h.below p.1)) (hd.inter (measurable_snd hc.measurable)) hz).sub
      (Repair.measurable_pressure_family S (A := fun p => (D p)ᶜ ∩ C)
        (fun p => clip_window hc (h.below p.1).compl)
        (hd.compl.inter (measurable_snd hc.measurable)) hz)).div_const _)

theorem cutFlux_bound (hm : SiteBound S M)
    (hn : ∀ t ∈ Ioo a b, ∀ x, V t x ∈ Icc 0 L) (C : Set ℂ) (T : ℝ) :
    ∀ᵐ p ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-T) 0)),
      ‖cutFlux S f V C p‖ ≤ L*M := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with p hp
  obtain ⟨hl,hu⟩ := hn _ hp p.2
  rw [cutFlux,norm_mul,Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs]
  exact mul_le_mul hu (cutPressure_bound hm _ _ _) (abs_nonneg _) (hl.trans hu)

theorem core_finite (h : Path f a b) (hm : SiteBound S M)
    (hv : Measurable (Function.uncurry V))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun u => f u x) (V t x) t)
    (hn : ∀ t ∈ Ioo a b, ∀ x, V t x ∈ Icc 0 L)
    (hl : T ≤ l) (q H : ℝ) :
    core S f a b l q H T =
      ∫ p, cutFlux S f V (W l q H) p
        ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-T) 0)) := by
  have hi := Integrable.of_bound
    (h.measurable_cutFlux S hv (window_W l q H)).aestronglyMeasurable (L*M)
    (cutFlux_bound (f := f) hm hn _ T)
  rw [integral_prod_symm _ hi,core,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [h.vertical S q H (g := fun t => V t x)
    (show x ∈ Ioo (-l) 0 from ⟨(neg_le_neg hl).trans_lt hx.1,hx.2⟩)
    (fun t ht => hd t ht x) (fun t ht => (hn t ht x).1),integral_Ioc_eq_integral_Ioo]
  rfl

end Path
end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
