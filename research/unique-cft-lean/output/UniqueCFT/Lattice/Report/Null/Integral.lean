module

public import UniqueCFT.Lattice.Report.Lift.Pair
public import UniqueCFT.Lattice.Report.Lift.Encoded
public import UniqueCFT.Lattice.Report.Null.FixedMean
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-! Cylinder convergence gives convergence of arbitrary continuous
readings on the full alphabet. A continuous reading may also depend
on a parameter converging in a separate topological space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory Filter
open scoped Classical Topology

namespace Null

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {O : Finset Site} {f g : (Site → A) → ℝ}

theorem finite_average (M : Measure (Site → A)) [IsFiniteMeasure M]
    (a : A) (hf : Reads O f) :
    (∫ y, f y ∂M) = ∑ z : ↥O → A, M.real (record O (Update.fill O a z)) *
      f (Update.fill O a z) := by
  have he (z : ↥O → A) : atom O z = record O (Update.fill O a z) := by
    rw [record_eq_cylinder,cylinder,show O.restrict (Update.fill O a z) = z from
      funext fun j => by simp [Update.fill,j.property]]
    rfl
  conv_lhs =>
    arg 2
    ext x
    rw [Lift.reading_partition a hf]
  rw [integral_finsetSum _ (fun z _ => (integrable_const _).indicator (measurable_atom z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator (measurable_atom z),setIntegral_const,smul_eq_mul,he]

variable [TopologicalSpace A] [DiscreteTopology A]

theorem integral_dist (M : Measure (Site → A)) [IsProbabilityMeasure M]
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (he : ∀ x, |f x-g x| ≤ ε) :
    dist (∫ y, f y ∂M) (∫ y, g y ∂M) ≤ ε := by
  rw [dist_eq_norm,← integral_sub (integrable_reading M hf) (integrable_reading M hg)]
  exact (norm_integral_le_of_norm_le_const (C := ε)
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (he x))).trans_eq (by simp)

variable {M : ℕ → Measure (Site → A)} [∀ n, IsProbabilityMeasure (M n)]
    {N : Measure (Site → A)} [IsProbabilityMeasure N]

theorem integral_limit (a : A)
    (hm : ∀ O : Finset Site, ∀ x, Tendsto (fun n => (M n).real (record O x))
      atTop (𝓝 (N.real (record O x)))) (hf : Continuous f) :
    Tendsto (fun n => ∫ y, f y ∂M n) atTop (𝓝 (∫ y, f y ∂N)) := by
  have : Nonempty A := ⟨a⟩
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨l,hl⟩ := finite_reading a hf (show 0 < ε/4 by positivity)
  let h := f ∘ Radial.cut a l
  have hr : Reads (box l) h := cut_reads a l f
  have hh : Tendsto (fun n => ∫ y, h y ∂M n) atTop (𝓝 (∫ y, h y ∂N)) := by
    simp_rw [finite_average _ a hr]
    exact tendsto_finsetSum _ fun z _ => (hm _ _).mul_const _
  filter_upwards [Metric.tendsto_nhds.mp hh (ε/4) (by positivity)] with n hn
  have h₁ := integral_dist (M n) hf hr.continuous hl
  have h₂ := integral_dist N hf hr.continuous hl
  rw [dist_comm] at h₂
  exact (dist_triangle _ (∫ y, h y ∂M n) _).trans_lt
    ((add_le_add h₁ ((dist_triangle _ (∫ y, h y ∂N) _).trans
      (add_le_add hn.le h₂))).trans_lt (by linarith))

theorem integral_moving {X : Type*} [TopologicalSpace X] {x : X} {u : ℕ → X}
    (a : A) (hm : ∀ O : Finset Site, ∀ z, Tendsto (fun n => (M n).real (record O z))
      atTop (𝓝 (N.real (record O z)))) (hu : Tendsto u atTop (𝓝 x))
    (g : X → (Site → A) → ℝ) (hg : Continuous g.uncurry) :
    Tendsto (fun n => ∫ y, g (u n) y ∂M n) atTop (𝓝 (∫ y, g x y ∂N)) := by
  have hc (v : X) : Continuous (g v) := hg.comp (continuous_const.prodMk continuous_id)
  have ht := integral_limit a hm (hc x)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨U,hU,h⟩ := isCompact_univ.mem_uniformity_of_prod (f := g)
    hg.continuousOn (Set.mem_univ x) (Metric.dist_mem_uniformity (half_pos he))
  rw [nhdsWithin_univ] at hU
  filter_upwards [hu.eventually hU,Metric.tendsto_nhds.mp ht _ (half_pos he)] with n hn h'
  have hh := integral_dist (M n) (hc (u n)) (hc x) (ε := ε/2) fun y => by
    rw [← Real.dist_eq]
    exact (show dist (g (u n) y) (g x y) < ε/2 from h _ hn y (Set.mem_univ _)).le
  exact (dist_triangle _ (∫ y, g x y ∂M n) _).trans_lt ((add_lt_add_of_le_of_lt hh h').trans_eq
    (add_halves ε))

end Null

namespace Lift.Mixed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ k, Allowed P (s k)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {R : ℝ} [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]

theorem table_limit (h : Mixed s W μ K) (hL : Local K R) (O : Finset Site)
    (x : Site → P.menu.A) :
    Tendsto (fun k => (Instrument.table (W k).copies ν.val).real (Report.record O x))
      atTop (𝓝 ((table μ hL).real (Report.record O x))) := by
  simp_rw [Instrument.table_record,table_record]
  exact h.mass_limit O x

end Lift.Mixed
end UniqueCFT.Report
end
