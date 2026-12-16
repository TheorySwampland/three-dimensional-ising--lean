module

public import UniqueCFT.Lattice.Report.Null.FullReverse
public import UniqueCFT.Lattice.Report.Null.Integral
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The finite tower pairing for the continuum law extends to every
continuous reading. The coarse and fine exhaustions are taken at
matching scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw} {R : ℝ} {K : Kernel A} (hK : Local K R) (a : A)

theorem average_table (T : Finset Site) (f : (Site → A) → ℝ) :
    average μ K a T f = ∫ x, f (Update.fill T a (T.restrict x)) ∂table μ hK := by
  have hr : Reads T (fun x => f (Update.fill T a (T.restrict x))) :=
    fun x y hxy => congrArg (fun z => f (Update.fill T a z))
      (funext fun j : ↥T => hxy j.val j.property)
  rw [Null.finite_average _ a hr]
  have he (z : ↥T → A) : T.restrict (Update.fill T a z) = z :=
    funext fun j => by simp [Update.fill,j.property]
  simp only [average,priorMass,he,table_record]

variable [TopologicalSpace A] [DiscreteTopology A] {f : (Site → A) → ℝ}

omit [DiscreteTopology A] in
theorem average_exhaust {T : ℕ → Finset Site} (ht : ∀ S, ∀ᶠ j in atTop, S ⊆ T j)
    (hf : Continuous f) :
    Tendsto (fun j => average μ K a (T j) f) atTop (𝓝 (∫ x, f x ∂table μ hK)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hx (x : Site → A) :
      Tendsto (fun j => Update.fill (T j) a ((T j).restrict x)) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [ht {i}] with j hj
    simp [Update.fill,hj (Finset.mem_singleton_self i)]
  simp_rw [average_table hK]
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun j => ((measurable_of_finite (fun z => f (Update.fill (T j) a z))).comp
      (Finset.measurable_restrict (T j))).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => hC _ (Set.mem_univ _))
    (ae_of_all _ fun x => (hf.tendsto x).comp (hx x))

theorem paired_exhaust (hf : Continuous f) (O : Finset Site) (x : Site → A) :
    Tendsto (fun j => paired μ K a f O x (box j)) atTop
      (𝓝 (∫ y in Report.record O x, f y ∂table μ hK)) := by
  have : Nonempty A := ⟨a⟩
  have he : (fun y => f y * indicator O x y) = (Report.record O x).indicator f := by
    funext y
    by_cases hy : ∀ i ∈ O, y i = x i
    · rw [Set.indicator_of_mem (show y ∈ Report.record O x from hy),indicator,ite_eq_left hy,mul_one]
    · rw [Set.indicator_of_notMem (show y ∉ Report.record O x from hy),indicator,ite_eq_right hy,mul_zero]
  have h := average_exhaust (μ := μ) hK a eventually_subset_box
    (hf.mul (indicator_reads O x).continuous)
  change Tendsto _ _ (𝓝 (∫ y, f y * indicator O x y ∂table μ hK)) at h
  conv_rhs at h =>
    rw [he,integral_indicator (measurable_record _ _)]
  exact h

theorem pair_integral (hf : Continuous f) (O : Finset Site) (x : Site → A) :
    pair μ K a f O x = ∫ y in Report.record O x, f y ∂table μ hK :=
  tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_,paired_exhaust hK a hf O x⟩)
    (paired_exhaust hK a hf O x)

end

namespace Mixed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {K : Kernel P.menu.A}
    {μ : FieldLaw} {R : ℝ}
    {n : ℕ} {Y : ∀ j, Allowed P (s j*n)} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {u : Space P.menu.A}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {f : (Site → P.menu.A) → ℝ} (hm : Mixed s W μ K)
    (hY : Mixed (fun j => s j*n) Y μ K) (hK : Local K R)
    (hr : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))

include hm hY hK hr hu

theorem reverse_word (hf : Continuous f) (O : Finset Site) (x : Site → P.menu.A) :
    (∫ y in Report.record O x, D.reverse u f y ∂table μ hK) =
      ∫ z, factor D u O x z * f z ∂table μ hK := by
  have : Nonempty P.menu.A := ⟨a⟩
  have hg := hm.reverse_full_continuous hK hr hu hf
  have hv := paired_exhaust (μ := μ) hK a hg O x
  have ht := average_exhaust (μ := μ) hK a (cells_exhaust D.positive)
    ((factor_reads D u O x).continuous.mul hf)
  let G := fun j y => finiteBack μ K D u (box j) y f
  have hl : Tendsto (fun j => paired μ K a (G j) O x (box j)) atTop
      (𝓝 (∫ z, factor D u O x z * f z ∂table μ hK)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_subset_box O] with j hj
    exact (hm.finite_tower hY hK hr hu hj x f).symm
  apply tendsto_nhds_unique hv
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (hm.full_uniform_back hK hr hu hf)
      (ε/2) (half_pos he),Metric.tendsto_nhds.mp hl (ε/2) (half_pos he)] with j hj h'
  have he' (z) : |D.reverse u f z-G j z| ≤ ε/2 := by
    rw [← Real.dist_eq]
    exact (hj z).le
  exact (dist_triangle _ (paired μ K a (G j) O x (box j)) _).trans_lt
    ((add_lt_add_of_le_of_lt (hm.paired_gap a O x (box j) he') h').trans_eq (add_halves ε))

end Mixed
end UniqueCFT.Report.Lift
end
