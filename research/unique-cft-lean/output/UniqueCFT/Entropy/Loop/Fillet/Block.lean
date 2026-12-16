module

public import UniqueCFT.Entropy.Loop.Fillet.Interior
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A length shift on a common finite cut is a difference of two
block integrals plus a single short strip in the flat interior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Real TwoSided
open scoped Interval

variable {S : Finset Site → ℝ} {M l q h D T R b δ a c u : ℝ}

def block (S : Finset Site → ℝ) (l q h D a c : ℝ) :=
  ∫ y in Ioc 0 D, ∫ x in Ioc a c, P S l q h y x

def total (S : Finset Site → ℝ) (l q h D T R : ℝ) :=
  block S l q h D (-l) (-T+R)

theorem P_integrable (hm : SiteBound S M) (l q h y a c : ℝ) :
    IntegrableOn (P S l q h y) (Ioc a c) :=
  Integrable.of_bound (measurable_P S l q h measurable_const
    measurable_id').aestronglyMeasurable M (.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact P_bound hm _ _ _ _ _)

theorem block_integrable (hm : SiteBound S M) (l q h D a c : ℝ) :
    IntegrableOn (fun y => ∫ x in Ioc a c, P S l q h y x) (Ioc 0 D) := by
  have he : Integrable (fun z : ℝ × ℝ => P S l q h z.1 z.2)
      ((volume.restrict (Ioc 0 D)).prod (volume.restrict (Ioc a c))) :=
    Integrable.of_bound (measurable_P S l q h measurable_fst
      measurable_snd).aestronglyMeasurable M (.of_forall fun _ => by
        rw [Real.norm_eq_abs]
        exact P_bound hm _ _ _ _ _)
  exact he.integral_prod_left

theorem block_append (hm : SiteBound S M) (hac : a ≤ c) (hcu : c ≤ u) :
    block S l q h D a c + block S l q h D c u = block S l q h D a u := by
  unfold block
  rw [← integral_add (block_integrable hm _ _ _ _ _ _) (block_integrable hm _ _ _ _ _ _)]
  apply integral_congr_ae
  filter_upwards with y
  have hh : Disjoint (Ioc a c) (Ioc c u) := Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  rw [← setIntegral_union hh measurableSet_Ioc
    (P_integrable hm _ _ _ _ _ _) (P_integrable hm _ _ _ _ _ _),Ioc_union_Ioc_eq_Ioc hac hcu]

theorem block_bound (hD : 0 ≤ D) (hac : a ≤ c)
    (hh : ∀ y ∈ Ioc 0 D, ∀ x ∈ Ioc a c, |P S l q h y x| ≤ δ) :
    |block S l q h D a c| ≤ δ*(c-a)*D := by
  have h₁ (y : ℝ) (hy : y ∈ Ioc 0 D) :
      ‖∫ x in Ioc a c, P S l q h y x‖ ≤ δ*(c-a) := by
    have he := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := P S l q h y) measure_Ioc_lt_top
      (fun x hx => (Real.norm_eq_abs _).trans_le (hh y hy x hx))
    rwa [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hac)] at he
  have he := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun y => ∫ x in Ioc a c, P S l q h y x) measure_Ioc_lt_top h₁
  rwa [Real.volume_real_Ioc,sub_zero,max_eq_left hD,Real.norm_eq_abs] at he

theorem block_compare (hm : SiteBound S M) (hR : 0 ≤ R) (hl : T ≤ l) :
    (∫ y in Ioc 0 D, ∫ x in Ioc (-l) (-T),
      P S (l-R) (q+R) h y (x+R) - P S l q h y x) =
      total S (l-R) (q+R) h D T R - total S l q h D T R +
        block S l q h D (-T) (-T+R) := by
  have hp := neg_le_neg hl
  have hh := add_le_add_left hp R
  unfold total
  rw [← block_append hm hp (le_add_of_nonneg_right hR),sub_add_eq_sub_sub,
    sub_add_cancel,show -(l-R) = -l+R by ring]
  unfold block
  rw [← integral_sub (block_integrable hm _ _ _ _ _ _) (block_integrable hm _ _ _ _ _ _)]
  apply integral_congr_ae
  filter_upwards with y
  have hi : IntegrableOn (fun x => P S (l-R) (q+R) h y (x+R)) (Ioc (-l) (-T)) :=
    Integrable.of_bound (measurable_P S _ _ _ measurable_const
      (measurable_id'.add_const _)).aestronglyMeasurable M (.of_forall fun _ => by
        rw [Real.norm_eq_abs]
        exact P_bound hm _ _ _ _ _)
  rw [integral_sub hi (P_integrable hm _ _ _ _ _ _),← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le hh]

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
