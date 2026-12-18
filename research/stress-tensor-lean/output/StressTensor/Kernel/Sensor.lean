module

public import StressTensor.Kernel.Geometry
public import StressTensor.KernelScale.Center
import IsingI.Auxiliary

/-! A sensor can be placed between the observed record and any fixed
compact remote test, using an arbitrarily small enlargement of the
magnetic region. The enlargement is chosen before the remote test. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Observation UniqueCFT.Coupling
open KernelScale (space)
open KernelGerm (Screens Localizes)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {x : Point 2} {m t Δ : ℝ}

theorem screen_inner (r : Realization ν p a μ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 x))
    (hm : 0 < m) (ht : m < t) :
    Screens r (inner a o m) {w | m < dist w x} (ball x t) := by
  intro D hc hd T hT ε hε
  obtain ⟨b, hb, he⟩ := compact_outside hc hd
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hb ht)
  obtain ⟨hyb, hyt⟩ := lt_min_iff.mp hy'
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ r.limit
  refine exists_local_sensor (mΞ := localField (ball x t))
    (V := ball x t) (fun _ _ hv => mem_ball.mpr (hv.trans hyt)) r.limit hK (r.windows _)
    ho hm.le hy (UniqueCFT.tendsto_floor_distance r.limit.1 hm tendsto_const_nhds)
    (UniqueCFT.tendsto_floor_distance r.limit.1 (hm.trans hy) tendsto_const_nhds)
    (Eventually.of_forall fun _ _ hi => mem_inner.mp hi) ?_ hε
  filter_upwards [Metric.tendsto_nhds.mp ho _ (sub_pos.mpr hyb)] with n hn i hi
  refine le_of_not_gt fun h => ?_
  have h₁ := (mem_inner_iff r.limit.1 (hm.trans hy).le).mp (mem_inner.mpr h.le)
  have h₂ := (he _ (hT n i hi)).trans (dist_triangle _ (latticePoint (a n) (o n)) x)
  linarith only [h₁, h₂, hn]

theorem screen_outer (r : Realization ν p a μ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 x))
    (hm : 0 < m) (ht : t < m) :
    Screens r (outer a o m) (ball x m) {w | t < dist w x} := by
  intro D hc hd T hT ε hε
  obtain ⟨b, hb, hb', he⟩ := compact_inside hc hm hd
  obtain ⟨y, hy, hym⟩ := exists_between (max_lt hb' ht)
  obtain ⟨hby, hty⟩ := max_lt_iff.mp hy
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ r.limit
  refine Nonempty.map (Sensor.symm (mΞ := localField {w | t < dist w x})) ?_
  refine exists_local_sensor (mΞ := localField {w | t < dist w x})
    (V := {w | t < dist w x}) (fun _ hv _ => hty.trans hv) r.limit hK (r.windows _)
    ho (hb.trans hby).le hym (UniqueCFT.tendsto_floor_distance r.limit.1
      (hb.trans hby) tendsto_const_nhds)
    (UniqueCFT.tendsto_floor_distance r.limit.1 hm tendsto_const_nhds)
    ?_ (Eventually.of_forall fun _ _ hi => (mem_outer.mp hi).2.le) hε
  filter_upwards [Metric.tendsto_nhds.mp ho _ (sub_pos.mpr hby)] with n hn i hi
  refine mem_inner.mp ((mem_inner_iff r.limit.1 (hb.trans hby).le).mpr ?_)
  refine (dist_triangle _ x _).trans ?_
  rw [dist_comm x]
  exact (add_le_add (he _ (hT n i hi)) hn.le).trans_eq (add_sub_cancel _ _)

theorem localizes_inner (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 x)) (hm : 0 < m) :
    Localizes r (inner a o m) (ball x m) {w | m < dist w x} := by
  intro f hf δ hδ
  have ht := KernelScale.tendsto_ball_center r.limit hs hm (tendsto_const_nhds (x := x))
    (show Tendsto (fun b : ℝ => b) (𝓝[>] m) (𝓝 m) from nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := f))
  rw [hf] at ht
  obtain ⟨t, hv, ht'⟩ := ((ht.norm.eventually_lt_const (by simpa using hδ :
    ‖(0 : Lp ℝ 2 μ.toMeasure)‖ < δ)).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨ball x t, ball_subset_ball (le_of_lt ht'), hv, screen_inner r ho hm ht'⟩

theorem localizes_outer (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 x)) (hm : 0 < m) :
    Localizes r (outer a o m) {w | m < dist w x} (ball x m) := by
  intro f hf δ hδ
  have ht := KernelScale.tendsto_exterior_center r.limit hs hm (tendsto_const_nhds (x := x))
    (show Tendsto (fun b : ℝ => b) (𝓝[<] m) (𝓝 m) from nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := f))
  rw [hf] at ht
  obtain ⟨t, hv, ht'⟩ := ((ht.norm.eventually_lt_const (by simpa using hδ :
    ‖(0 : Lp ℝ 2 μ.toMeasure)‖ < δ)).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have htm : t < m := ht'
  exact ⟨{w | t < dist w x}, fun _ hw => htm.trans hw, hv, screen_outer r ho hm htm⟩

end StressTensor.Kernel
end
