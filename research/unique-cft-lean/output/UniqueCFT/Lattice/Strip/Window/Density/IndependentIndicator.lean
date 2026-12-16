module

public import UniqueCFT.Lattice.Strip.Window.Density.IndependentSpace
public import UniqueCFT.Lattice.Strip.Window.Density.IndependentLimit
public import UniqueCFT.Lattice.Strip.Window.Interior.Join
public import UniqueCFT.Entropy.Planar.Total

/-!
# Events in the joined record

For a rectangle of two germ events, recover each indicator on its own
pattern. Their product converges on both sampling spaces. Rectangles
generate the joined record up to null sets by the local generation
theorem for the two boundaries.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Density

open Entropy Kosaki MeasureTheory Filter Coupling Likelihood Set QFTModel.Ising3D
open UniqueCFT.Transfer (germSpace bulkMap)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {A B : ℕ → Finset PlaneSite} {U V : Set ℂ}

abbrev simultaneousSpace (A B : ℕ → Finset PlaneSite) :=
  simultaneous (bulkMap μ) (Germ.embed (limit_law μ) (germSpace μ univ))
    (fun n => jointMap (sample_law r n) (A n) (B n))
    (fun n => splitMap (sample_law r n) (A n) (B n))

private theorem eventRead (ha : Germ.Limit r.measure (limit_law μ) (germSpace μ U) A)
    {s : Set TemperedField} (hs : MeasurableSet[localGerm U] s) :
    ∃ f : ∀ n, Pattern (A n) → ℝ, (∀ n w, |f n w| ≤ 1) ∧
      TendstoInMeasure (law μ) (fun n ω => f n (Germ.read r.spin A n ω)) atTop
        (s.indicator (fun _ => (1 : ℝ)) ∘ Prod.fst) := by
  refine Germ.bounded_field_read r ha (.of_forall fun _ => Finset.Subset.refl _)
    (measurable_const.indicator hs) (.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

private theorem event_mem {s : Set TemperedField} (hs : MeasurableSet[localGerm U] s) :
    indicatorConstLp 2 (localGerm_le U _ hs) (measure_ne_top μ.toMeasure _) (1 : ℝ) ∈
      germSpace μ univ := by
  apply lpMeas_mono μ.toMeasure (localGerm_mono (subset_univ U))
  exact mem_lpMeas_indicatorConstLp (localGerm_le U) hs _

theorem indicator_mem (ha : Germ.Limit r.measure (limit_law μ) (germSpace μ U) A)
    (hb : Germ.Limit r.measure (limit_law μ) (germSpace μ V) B)
    {s t : Set TemperedField} (hs : MeasurableSet[localGerm U] s)
    (ht : MeasurableSet[localGerm V] t) (he : MeasurableSet (s ∩ t)) :
    indicatorConstLp 2 he (measure_ne_top μ.toMeasure _) (1 : ℝ) ∈
      simultaneousSpace r A B := by
  obtain ⟨f,bf,hf⟩ := eventRead r ha hs
  obtain ⟨g,bg,hg⟩ := eventRead r hb ht
  have mf n := (measurable_of_finite (f n)).comp (Germ.measurable_read r.measure A n)
  have mg n := (measurable_of_finite (g n)).comp (Germ.measurable_read r.measure B n)
  let x := indicatorConstLp 2 he (measure_ne_top μ.toMeasure _) (1 : ℝ)
  let y : Germ.Plane μ := ⟨_,productVector_mem (event_mem hs) (event_mem ht)⟩
  let F (n : ℕ) (w : Pattern (A n) × Pattern (B n)) := f n w.1 * g n w.2
  refine ⟨y,F,?_,?_⟩
  · refine strong_product mf mg (fun n _ => bf n _) (fun n _ => bg n _) hf hg
      (fun n => jointMap_ae (sample_law r n) _ _ (F n)) ?_
    refine (Lp.coeFn_compMeasurePreserving x (limit_law μ)).trans
      (((limit_law μ).quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn).trans ?_)
    refine .of_forall fun ω => ?_
    by_cases h₁ : ω.1 ∈ s <;> by_cases h₂ : ω.1 ∈ t <;> simp [h₁,h₂]
  · refine strong_split_product mf mg (fun n _ => bf n _) (fun n _ => bg n _) hf hg
      (fun n => splitMap_ae (sample_law r n) _ _ (F n)) ?_
    let L := (limit_law μ).prod (limit_law μ)
    exact (Lp.coeFn_compMeasurePreserving y.val L).trans
      (L.quasiMeasurePreserving.ae_eq_comp
        (productVector_ae_of indicatorConstLp_coeFn indicatorConstLp_coeFn))

theorem germ_le_simultaneous (ha : Germ.Limit r.measure (limit_law μ) (germSpace μ U) A)
    (hb : Germ.Limit r.measure (limit_law μ) (germSpace μ V) B)
    (hu : Narrow.CurveCover (frontier U)) (hv : Narrow.CurveCover (frontier V)) :
    germSpace μ (U ∪ V) ≤ (simultaneousSpace r A B).topologicalClosure := by
  unfold germSpace
  rw [Interior.pair_joined r hu hv]
  apply lpMeas_le_of_pi (sup_le (localGerm_le U) (localGerm_le V))
    Planar.generate_intersections Planar.pi_intersections
    (show univ ∈ Planar.intersections (localGerm U) (localGerm V) from
      ⟨univ,univ,MeasurableSet.univ,MeasurableSet.univ,univ_inter _⟩)
  rintro _ ⟨s,t,hs,ht,rfl⟩ he
  exact Submodule.le_topologicalClosure _ (indicator_mem r ha hb hs ht he)

end UniqueCFT.StripWindow.Density
end
