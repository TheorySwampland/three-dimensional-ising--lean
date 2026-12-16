module

public import UniqueCFT.Entropy.Loop.Fillet.Sandwich
public import UniqueCFT.Entropy.Loop.Fillet.Block
import Mathlib.Tactic.Linarith

/-! Uniform comparison of remote columns with a single flat reference.
The comparison error is nonnegative and additive in the height interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Filter TwoSided

def toll (S : Finset Site → ℝ) (l q H T R D : ℝ) :=
  ∫ y in Ioc 0 D, ∫ x in Ioc (-l) (-T), P S (l-R) (q+R) H y (x+R) - P S l q H y x

def segment (S : Finset Site → ℝ) (f : ℝ → ℝ → ℝ) (a b l q H T : ℝ) (y : ℝ) :=
  ∫ x in Ioc (-l) (-T), incoming S f a b l q H (Complex.mk x y)

variable {S : Finset Site → ℝ} {M : ℝ} {f : ℝ → ℝ → ℝ} {a b l q H R d e x y T D : ℝ}

theorem toll_nonneg (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hR : 0 < R) (l q H x y : ℝ) :
    0 ≤ P S (l-R) (q+R) H y (x+R) - P S l q H y x := by
  rw [shifted_P hs hm he,sub_nonneg]
  apply pressure_order hs hm he (window_W _ _ _) (inset_measurable _ _ _) (measurable_platform _ _)
  rintro w ⟨hw,_⟩
  exact hw.imp_right fun hw => ⟨hw.1,hw.2.1.trans (neg_neg_of_pos hR),hw.2.2⟩

theorem toll_integrable (hm : SiteBound S M) (l q H T R D : ℝ) :
    IntegrableOn (fun y => ∫ x in Ioc (-l) (-T),
      P S (l-R) (q+R) H y (x+R) - P S l q H y x) (Ioc 0 D) := by
  have hi : Integrable (fun z : ℝ × ℝ =>
      P S (l-R) (q+R) H z.1 (z.2+R) - P S l q H z.1 z.2)
      ((volume.restrict (Ioc 0 D)).prod (volume.restrict (Ioc (-l) (-T)))) := by
    refine Integrable.of_bound ((measurable_P S _ _ _ measurable_fst (measurable_snd.add_const R)).sub
      (measurable_P S _ _ _ measurable_fst measurable_snd)).aestronglyMeasurable (M+M) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (P_bound hm _ _ _ _ _) (P_bound hm _ _ _ _ _))
  exact hi.integral_prod_left

theorem toll_shift_integrable (hm : SiteBound S M) (l q H T R y : ℝ) :
    IntegrableOn (fun x => P S (l-R) (q+R) H y (x+R)) (Ioc (-l) (-T)) :=
  Integrable.of_bound (measurable_P S _ _ _ measurable_const
    (measurable_id'.add_const _)).aestronglyMeasurable M (.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact P_bound hm _ _ _ _ _)

namespace Plateau

variable (h : Plateau f a b R d e)
include h

theorem shift_nonneg : 0 ≤ d := (h.bounds (-R)).1.trans_eq h.first

theorem segment_bound (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (q H : ℝ) (hR : 0 < R) (hT : R ≤ T) (hy : y ∈ Ico d e) (l : ℝ) :
    segment S f a b l q H T y - (∫ x in Ioc (-l) (-T), P S l q H y x) ∈
      Icc 0 (∫ x in Ioc (-l) (-T), P S (l-R) (q+R) H y (x+R) - P S l q H y x) := by
  have hi : IntegrableOn (fun x => incoming S f a b l q H (Complex.mk x y))
      (Ioc (-l) (-T)) :=
    Integrable.of_bound ((h.measurable_incoming S l q H).comp
      (Complex.measurableEquivRealProd.symm.measurable.comp
        (measurable_id'.prodMk measurable_const))).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cutPressure_bound hm _ _ _)
  have hx := fun x (hx : x ∈ Ioc (-l) (-T)) =>
    h.sandwich hs hm he q H hR (Ioc_subset_Ioc_right (neg_le_neg hT) hx) hy
  have hj := toll_shift_integrable hm l q H T R y
  have hk := P_integrable hm l q H y (-l) (-T)
  rw [integral_sub hj hk]
  refine ⟨sub_nonneg.mpr (integral_mono_ae hk hi ?_),sub_le_sub ?_ le_rfl⟩
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun x h => (hx x h).1
  exact integral_mono_ae hi hj ((ae_restrict_mem measurableSet_Ioc).mono fun x h => (hx x h).2)

end Plateau
end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
