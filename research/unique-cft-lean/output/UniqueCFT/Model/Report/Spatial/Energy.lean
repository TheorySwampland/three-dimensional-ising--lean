module

public import UniqueCFT.Model.Report.Spatial.CubeChart
public import UniqueCFT.Selection.ChartSubspace
public import UniqueCFT.Model.Report.PhysicalSubset

/-! A point of energy control in the cubic strong topology gives
endpoint rigidity for a non-isolated family of actual magnetic
profiles, with no bound on the rate of convergence to that family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D Filter Spatial Selection Rigidity Set
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V U A : Set LawProfile} {x : LawProfile} {r : ℝ}
    {C : Chart P n w a D.slot g V} {G : MenuAction Cube.action P.menu}

theorem Physical.code_sector (R : Physical D C x)
    (ht : ∀ j, C.point j ∈ sector G w a) : R.code ∈ sector G w a := by
  have h : R.code ∈ C.fiber x := by rw [R.fiber]; exact mem_singleton _
  obtain ⟨j,_,_,hj⟩ := h
  exact (sector_closed G w a).mem_of_tendsto hj (.of_forall fun k => ht (j k))

theorem Chart.sector_endpoint {i : P.menu.I} (C : Chart P n w a i g V)
    (ht : ∀ j, C.point j ∈ sector G w a)
    (hv : V ∈ 𝓝 x) (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) U) (hc : U ⊆ clusterSet (magneticOrbit ν p))
    {q : Space P.menu.A} (hf : C.fiber x = {q})
    (he : EnergyAt (C.block.domain ∩ (sector G w a : Set (Space P.menu.A))) C.block.step q) :
    ∃ W ∈ 𝓝 x, EndpointRigid (magneticOrbit ν p) U W := by
  obtain ⟨t,h⟩ := C.iterate
  obtain ⟨W,hW,d,E,hE,hb⟩ := he.confined (P.states_compact w a) C.point_mem
    C.shift hv hf ⟨t,fun j k hj hjk => ⟨⟨(h j k hj hjk).1,ht _⟩,(h j k hj hjk).2⟩⟩
  have ht' : C.orbit.RootBudget C.ratio W a :=
    fun S => ⟨_,E,hE,hb.post w.cost_pos.le (fun _ _ => C.rooted_distance S _ _)⟩
  exact ⟨W,hW,ht'.endpoint hr hp hs hc⟩

theorem CubeChart.subset_endpoint (L : CubeChart D C x)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) U) (hc : U ⊆ clusterSet (magneticOrbit ν p))
    (hA : A ⊆ U) (hne : ∀ z ∈ A, ∃ᶠ y in 𝓝 z, y ∈ A ∧ y ≠ z) (hx : x ∈ A)
    (ho : IsOpen V) (hv : x ∈ V) (hC : ∀ y ∈ U ∩ V, Nonempty (Physical D C y))
    (ht : ∀ j, C.point j ∈ sector L.action w a)
    (h : L.germ.Control) :
    ∃ y ∈ A, ∃ W ∈ 𝓝 y, EndpointRigid (magneticOrbit ν p) A W := by
  let B := C.block.domain ∩ (sector L.action w a : Set (Space P.menu.A))
  let S := Physical.codes D C A
  let J := L.chart.includePlane L.action
  let K := L.chart.part L.action
  let b := L.chart.base L.action L.mem
  have h₀ : b ∈ K := L.chart.mem
  have hu : J b ∈ S := ⟨x,⟨hx,hv⟩,L.state,L.chart.point.symm⟩
  have ha : ∀ y ∈ S, y ∈ B ∧ C.block.step y = y := by
    rintro _ ⟨_,_,R,rfl⟩
    exact ⟨⟨R.mem,R.code_sector ht⟩,R.fixed_code⟩
  have he : ∀ᶠ y in 𝓝 b, y ∈ K → J y ∈ B →
      L.chart.restrict L.action y ∈ K ∧ J (L.chart.restrict L.action y) = C.block.step (J y) := by
    filter_upwards [L.chart.restrict_agree L.action L.mem L.input L.spectral.odd]
      with y hy hy' hd
    exact hy hy' hd.1
  obtain ⟨q,hq,hq'⟩ := (L.germ.energy_in_subspace h
    (L.chart.includePlane_injective L.action) (L.chart.part_compact L.action) h₀
    (L.chart.cover_part L.action) he hu ha
    (Physical.codes_limit hr hp hs hc hA hne ho hC)).exists
  obtain ⟨y,⟨hy,hy'⟩,R,rfl⟩ := hq
  obtain ⟨W,hW,hw⟩ := C.sector_endpoint ht (ho.mem_nhds hy') hr hp hs hc R.fiber hq'
  exact ⟨y,hy,W,hW,fun s t z z' hz hz' => hw s t z z' (hA hz) (hA hz')⟩

end UniqueCFT.Report.Radial
end
