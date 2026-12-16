module

public import UniqueCFT.Entropy.Loop.Corner.PivotHeight
public import UniqueCFT.Entropy.Loop.Corner.PivotSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the central strip, each vertical speed dominates T/4.
Integrate the slice inequality in x. The nonnegative remainder
outside the strip may be retained with no additional factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Real Set MeasureTheory Filter

variable {s T A M x β : ℝ} {G : ℂ → ℝ}

theorem pivotSpeed_lower (hs : 0 ≤ s) (ht : 4*s < T) (ha : 2*A ≤ T)
    (hx : x ∈ Ioo (-A) A) (hβ : β ∈ Icc 0 (π/2)) :
    T/4 ≤ pivotSpeed s T β x := by
  have hp : 0 < T := by linarith only [hs,ht]
  have hc := pivot_cos_pos hβ
  have hu : max |x| (s*sin (β/2)) ≤ T/2 :=
    max_le ((abs_lt.mpr hx).le.trans (by linarith only [ha]))
      ((mul_le_of_le_one_right hs (sin_le_one _)).trans (by linarith only [ht,hp]))
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (cos_le_one (β/2)) 2) hp.le
  rw [pivotSpeed,le_div_iff₀ (by positivity)]
  linarith only [hu,hh]

theorem change_core (hs : 0 ≤ s) (ht : 4*s < T) (ha : 2*A ≤ T)
    (hc : ∀ x, ContinuousOn (fun b => pivotHeight s T b x) (Icc 0 (π/2)))
    (hmono : ∀ x, |x| < T → StrictMonoOn (fun b => pivotHeight s T b x) (Icc 0 (π/2)))
    (hd : ∀ x β, β ∈ Icc 0 (π/2) →
      HasDerivAt (fun b => pivotHeight s T b x) (pivotSpeed s T β x) β)
    (hm : Measurable G) (hp : ∀ z, 0 ≤ G z) (hb : ∀ z, G z ≤ M)
    (hi : IntegrableOn G (added T (pivotHeight s T 0) (pivotHeight s T (π/2)))) :
    (∫ x in Ioo (-A) A, ∫ β in Ioo 0 (π/2), G (Complex.mk x (pivotHeight s T β x))) ≤
      4/T * ∫ z in added T (pivotHeight s T 0) (pivotHeight s T (π/2)), G z := by
  have hT : 0 < T := by linarith only [ht,hs]
  let W := added T (pivotHeight s T 0) (pivotHeight s T (π/2))
  have hw : MeasurableSet W :=
    (measurableSet_lt measurable_const ((measurable_room T).comp Complex.measurable_re)).inter
      ((measurableSet_le ((measurable_pivotHeight s T 0).comp Complex.measurable_re)
        Complex.measurable_im).inter (measurableSet_lt Complex.measurable_im
          ((measurable_pivotHeight s T (π/2)).comp Complex.measurable_re)))
  let H := W.indicator G ∘ Complex.measurableEquivRealProd.symm
  have hh : Integrable H (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
        (hi.integrable_indicator hw)
  have he : (∫ z in W, G z) = ∫ p, H p ∂volume.prod volume := by
    rw [← integral_indicator hw,
      ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rfl
  let F := fun p : ℝ × ℝ => G (Complex.mk p.1 (pivotHeight s T p.2 p.1))
  have hF : Measurable F := hm.comp (Complex.measurableEquivRealProd.symm.measurable.comp
    (measurable_fst.prodMk ((measurable_pivotHeight₂ s T).comp measurable_swap)))
  have hj : Integrable F ((volume.restrict (Ioo (-A) A)).prod (volume.restrict (Ioo 0 (π/2)))) :=
    Integrable.of_bound hF.aestronglyMeasurable M (.of_forall fun p => by
      unfold F; rw [Real.norm_of_nonneg (hp _)]; exact hb _)
  rw [he,integral_prod H hh]
  have hn : 0 ≤ᵐ[volume] fun x => ∫ y, H (x,y) := Eventually.of_forall fun x =>
    integral_nonneg fun y => Set.indicator_nonneg (fun z _ => hp z) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := Ioo (-A) A) hh.integral_prod_left hn) (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_ae hj.integral_prod_left (hh.integral_prod_left.integrableOn.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx' : |x| < T := (abs_lt.mpr hx).trans_le (by linarith only [ha,hT])
  change (∫ β in Ioo 0 (π/2), G (Complex.mk x (pivotHeight s T β x))) ≤
    4/T * ∫ y : ℝ, W.indicator G (Complex.mk x y)
  rw [show W = added T (pivotHeight s T 0) (pivotHeight s T (π/2)) from rfl,
    vertical_indicator hx']
  exact slice_le (d := fun β => pivotSpeed s T β x) (F := fun y => G (Complex.mk x y))
    hT (hc x) (hmono x hx') (fun β hβ => hd x β (Ioo_subset_Icc_self hβ))
    (fun _ hβ => pivotSpeed_lower hs ht ha hx (Ioo_subset_Icc_self hβ))
    (hm.comp (Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_const.prodMk measurable_id))) (fun _ => hp _) (fun _ => hb _)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
