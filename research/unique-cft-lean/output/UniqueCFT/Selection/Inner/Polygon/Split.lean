module

public import UniqueCFT.Selection.Inner.Polygon.Moment

/-! A tip estimate at one positive length controls the loss over the
entire unit arm. Below that length the full derivative is used; above
it, monotonicity suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


variable {j g f : ℝ → ℝ} {d v : ℝ}

theorem integral_tip_split (hv : v ∈ Ioc (0:ℝ) 1)
    (hi : IntegrableOn j (Ioc 0 1)) (hg : IntegrableOn g (Ioc 0 1))
    (hm : AntitoneOn g (Ici 0)) (hn : 0 ≤ g v)
    (hle : ∀ u ∈ Ioc (0:ℝ) v, g u ≤ j u) :
    (∫ u in Ioc 0 1, g u) ≤ (∫ u in Ioc 0 v, j u) + g v := by
  have h₁ : Ioc 0 v ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right hv.2
  have h₂ : Ioc v 1 ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_left hv.1.le
  have hdis : Disjoint (Ioc 0 v) (Ioc v 1) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  have he : Ioc 0 v ∪ Ioc v 1 = Ioc (0:ℝ) 1 := Ioc_union_Ioc_eq_Ioc hv.1.le hv.2
  rw [← he, setIntegral_union hdis measurableSet_Ioc (hg.mono_set h₁) (hg.mono_set h₂)]
  refine add_le_add (integral_mono_ae (hg.mono_set h₁) (hi.mono_set h₁)
    ((ae_restrict_mem measurableSet_Ioc).mono hle)) ?_
  have hu : (∫ u in Ioc v 1, g u) ≤ ∫ _ in Ioc v 1, g v := by
    refine integral_mono_ae (hg.mono_set h₂) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hm hv.1.le (hv.1.le.trans hu.1.le) hu.1.le
  rw [setIntegral_const, volume_real_Ioc, max_eq_left (sub_nonneg.mpr hv.2), smul_eq_mul] at hu
  exact hu.trans (mul_le_of_le_one_left hn (sub_le_self _ hv.1.le))

theorem integral_discarded (hv : v ∈ Ioc (0:ℝ) 1)
    (hi : IntegrableOn j (Ioc 0 1)) (hg : IntegrableOn g (Ioc 0 1))
    (hf : IntegrableOn f (Ioc 0 1)) (hm : AntitoneOn g (Ici 0)) (hn : 0 ≤ g v)
    (hle : ∀ u ∈ Ioc (0:ℝ) v, g u ≤ j u)
    (hb : ∀ u ∈ Ioc (0:ℝ) 1, f u ≤ g u + d * j u) :
    (∫ u in Ioc 0 1, f u) ≤ (∫ u in Ioc 0 v, j u) + g v + d * ∫ u in Ioc 0 1, j u := by
  have ht := integral_tip_split hv hi hg hm hn hle
  refine le_trans ?_ (add_le_add_left ht _)
  rw [← integral_const_mul, ← integral_add hg (hi.const_mul d)]
  exact integral_mono_ae hf (hg.add (hi.const_mul d)) ((ae_restrict_mem measurableSet_Ioc).mono hb)

end UniqueCFT.Selection.FiniteArm
end
