module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Line.Power
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import NonzeroQFT.RegularityPropagation
import Mathlib.Tactic.Abel

/-! Compact smearing of a family of parallel restrictions of a real
analytic function. Only a continuous choice of the real base points is
needed, so smooth transverse cutoffs can be included among the data. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Line

open Filter Metric
open scoped Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {K : Set Y} {f : E → ℂ} {g : Y → E} {e : E}

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (differentiableOn_integral_of_bounded_holomorphic)

private def Family (f : E → ℂ) (g : Y → E) (e : E) (S : Set Y) : Prop :=
  ∃ (D : Set Y) (r M : ℝ) (H : ℂ → Y → ℂ), S ⊆ D ∧ MeasurableSet D ∧ 0 < r ∧
    (∀ z, ‖z‖ < r → Measurable (H z)) ∧
    (∀ y, DifferentiableOn ℂ (fun z => H z y) (ball 0 r)) ∧
    (∀ z, ‖z‖ < r → ∀ y, ‖H z y‖ ≤ M) ∧
    ∀ t : ℝ, |t| < r → ∀ y ∈ D, H t y = f (t • e + g y)

omit [TopologicalSpace Y] [OpensMeasurableSpace Y] in
private theorem union {S T : Set Y} (hs : Family f g e S) (ht : Family f g e T) :
    Family f g e (S ∪ T) := by
  classical
  obtain ⟨D,r,M,H,hS,hD,hr,hm,hd,hb,he⟩ := hs
  obtain ⟨D',s,N,G,hT,hD',hs,hm',hd',hb',he'⟩ := ht
  refine ⟨D ∪ D',min r s,max M N,fun z => D.piecewise (H z) (G z),
    Set.union_subset_union hS hT,hD.union hD',lt_min hr hs,?_,?_,?_,?_⟩
  · intro z hz
    exact Measurable.piecewise hD (hm z (lt_min_iff.mp hz).1) (hm' z (lt_min_iff.mp hz).2)
  · intro y
    by_cases hy : y ∈ D
    · simp only [Set.piecewise_eq_of_mem _ _ _ hy]
      exact (hd y).mono (ball_subset_ball (min_le_left _ _))
    simp only [Set.piecewise_eq_of_notMem _ _ _ hy]
    exact (hd' y).mono (ball_subset_ball (min_le_right _ _))
  · intro z hz y
    by_cases hy : y ∈ D
    · simp only [Set.piecewise_eq_of_mem _ _ _ hy]
      exact le_max_of_le_left (hb z (lt_min_iff.mp hz).1 y)
    simp only [Set.piecewise_eq_of_notMem _ _ _ hy]
    exact le_max_of_le_right (hb' z (lt_min_iff.mp hz).2 y)
  intro t ht y hy
  by_cases h : y ∈ D
  · simp only [Set.piecewise_eq_of_mem _ _ _ h]
    exact he t (lt_min_iff.mp ht).1 y h
  simp only [Set.piecewise_eq_of_notMem _ _ _ h]
  exact he' t (lt_min_iff.mp ht).2 y (hy.resolve_left h)

private theorem family (hK : IsCompact K) (hg : Continuous g)
    (hf : ∀ y ∈ K, AnalyticAt ℝ f (g y)) (he : ‖e‖ ≤ 1) : Family f g e K := by
  classical
  apply hK.induction_on (p := Family f g e)
  · exact ⟨∅,1,0,fun _ _ => 0,Set.Subset.rfl,MeasurableSet.empty,one_pos,
      fun _ _ => measurable_const,fun _ => differentiableOn_const _,
      fun _ _ _ => (norm_zero : ‖(0:ℂ)‖ = 0).le,fun _ _ _ h => False.elim h⟩
  · rintro S T hst ⟨D,r,M,H,hT,h⟩
    exact ⟨D,r,M,H,hst.trans hT,h⟩
  · exact fun _ _ => union
  intro x hx
  obtain ⟨r,M,H,hr,hM,hc,hH⟩ := local_family (hf x hx) he
  let u (y : Y) := g y - g x
  let D := u ⁻¹' ball (0:E) r
  have hu : Continuous u := hg.sub continuous_const
  have ho : IsOpen D := isOpen_ball.preimage hu
  have hxD : x ∈ D := by simpa [D,u] using hr
  have hy (y : Y) (h : y ∈ D) := mem_ball_zero_iff.mp (show u y ∈ ball 0 r from h)
  refine ⟨D,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxD),D,r,M,
    fun z => D.piecewise (H z ∘ u) (fun _ => 0),Set.Subset.rfl,ho.measurableSet,hr,?_,?_,?_,?_⟩
  · intro z hz
    exact ((hc z hz).comp hu.continuousOn (fun _ h => h)).measurable_piecewise
      continuousOn_const ho.measurableSet
  · intro y
    by_cases h : y ∈ D
    · simp only [Set.piecewise_eq_of_mem _ _ _ h]
      exact (hH _ (hy _ h)).1
    simp only [Set.piecewise_eq_of_notMem _ _ _ h]
    exact differentiableOn_const _
  · intro z hz y
    by_cases h : y ∈ D
    · simp only [Set.piecewise_eq_of_mem _ _ _ h]
      exact (hH _ (hy _ h)).2.1 z hz
    simp only [Set.piecewise_eq_of_notMem _ _ _ h,norm_zero]
    exact hM
  intro t ht y h
  simp only [Set.piecewise_eq_of_mem _ _ _ h,Function.comp_apply,(hH _ (hy _ h)).2.2 t ht]
  congr 1
  unfold u
  abel

/-- Spatial integration over a fixed compact set gives a single
holomorphic extension of the real time integral on a disk. -/
theorem integral_extension [T2Space Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    (hK : IsCompact K) (hg : Continuous g) (hf : ∀ y ∈ K, AnalyticAt ℝ f (g y))
    (he : ‖e‖ ≤ 1) :
    ∃ (r : ℝ) (A : ℂ → ℂ), 0 < r ∧ DifferentiableOn ℂ A (ball 0 r) ∧
      ∀ t : ℝ, |t| < r → A t = ∫ y in K, f (t • e + g y) ∂μ := by
  obtain ⟨D,r,M,H,hsub,_,hr,hm,hd,hb,heq⟩ := family hK hg hf he
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  refine ⟨r,fun z => ∫ y in K, H z y ∂μ,hr,?_,?_⟩
  · exact differentiableOn_integral_of_bounded_holomorphic (H := H) (B := M) isOpen_ball hd
      (fun z hz => (hm z (mem_ball_zero_iff.mp hz)).aestronglyMeasurable)
      (fun z hz => hb z (mem_ball_zero_iff.mp hz))
  intro t ht
  exact setIntegral_congr_fun hK.measurableSet (fun y hy => heq t ht y (hsub hy))

end StressTensor.IsingIII.WardCharge.Observable.Local.Line
end
