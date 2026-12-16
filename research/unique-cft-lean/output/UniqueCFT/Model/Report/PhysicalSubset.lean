module

public import UniqueCFT.Model.Report.AnalyticSubset
public import UniqueCFT.Model.Report.Physical
public import UniqueCFT.Model.Report.Distinguish

/-! Transfer of non-isolation from magnetic observations to fixed
codes in one physical chart. Compactness of the whole code space is
used only for upper semicontinuity of the fibers. Distinguishability
of stable observations supplies injectivity in the other direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter Set Metric QFTModel.Ising3D Selection Rigidity
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {g : Gain P} {A G V : Set LawProfile}
    {x : LawProfile} {r : ℝ}

theorem Chart.fiber_near {i : P.menu.I} (C : Chart P n w a i g V)
    {q : Space P.menu.A} (hq : C.fiber x = {q})
    {U : Set (Space P.menu.A)} (hu : U ∈ 𝓝 q) : ∀ᶠ y in 𝓝 x, C.fiber y ⊆ U := by
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  have hh : C.fiber x ⊆ ball q δ := by rw [hq,singleton_subset_iff]; exact mem_ball_self hδ
  obtain ⟨W,hW,ht⟩ := ChartGrid.fiber_late (P.states_compact w a) C.point_mem isOpen_ball hh
  filter_upwards [eventually_eventually_nhds.mpr hW] with y hy
  rintro z ⟨j,hj,hz,hl⟩
  apply hd
  apply isClosed_closedBall.mem_of_tendsto hl
  filter_upwards [hj.eventually ht,hz.eventually hy] with k hk hk'
  exact ball_subset_closedBall (hk hk')

namespace Physical

variable {C : Chart P n w a D.slot g V}

def codes (D : Step P n w a) (C : Chart P n w a D.slot g V) (A : Set LawProfile) :
    Set (Space P.menu.A) :=
  {q | ∃ y ∈ A ∩ V, ∃ R : Physical D C y, R.code = q}

theorem codes_fixed (u : Space P.menu.A) (hu : u ∈ codes D C A) :
    u ∈ C.block.domain ∧ C.block.step u = u := by
  obtain ⟨_,_,R,rfl⟩ := hu
  exact ⟨R.mem,R.fixed_code⟩

theorem codes_limit (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hA : A ⊆ G) (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x)
    (ho : IsOpen V) (hC : ∀ y ∈ G ∩ V, Nonempty (Physical D C y))
    (u : Space P.menu.A) (hu : u ∈ codes D C A) :
    ∃ᶠ v in 𝓝 u, v ∈ codes D C A ∧ v ≠ u := by
  obtain ⟨x,⟨hx,hv⟩,R,rfl⟩ := hu
  rw [frequently_iff]
  intro U hU
  obtain ⟨y,⟨hy,hxy⟩,hy',hsub⟩ := ((hne x hx).and_eventually
    ((ho.eventually_mem hv).and (C.fiber_near R.fiber hU))).exists
  obtain ⟨S⟩ := hC y ⟨hA hy,hy'⟩
  have hs' : S.code ∈ C.fiber y := by rw [S.fiber]; exact mem_singleton _
  refine ⟨S.code,hsub hs',⟨y,⟨hy,hy'⟩,S,rfl⟩,?_⟩
  intro he
  apply hxy
  exact C.distinguish hr hp hs hc (hA hy) (hA hx) hs' (by
    rw [he,R.fiber]; exact mem_singleton _)

theorem energy_endpoint (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hA : A ⊆ G) (ho : IsOpen V)
    {u : Space P.menu.A} (hu : u ∈ codes D C A)
    (he : EnergyAt C.block.domain C.block.step u) :
    ∃ y ∈ A, ∃ U ∈ 𝓝 y, EndpointRigid (magneticOrbit ν p) A U := by
  obtain ⟨y,⟨hy,hv⟩,R,rfl⟩ := hu
  obtain ⟨U,hU,h⟩ := C.endpoint (ho.mem_nhds hv) hr hp hs hc R.fiber he
  exact ⟨y,hy,U,hU,fun s t x z hx hz => h s t x z (hA hx) (hA hz)⟩

theorem subset_endpoint (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hA : A ⊆ G) (hne : ∀ z ∈ A, ∃ᶠ y in 𝓝 z, y ∈ A ∧ y ≠ z) (hx : x ∈ A)
    (ho : IsOpen V) (hv : x ∈ V) (hC : ∀ y ∈ G ∩ V, Nonempty (Physical D C y))
    (R : Physical D C x) (H : AnalyticChart D (C.asBlock R.active) R.code)
    (M : Germ H.R H.x) {B : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}
    (hb : Relative B M.drift) (hd : Module.finrank ℝ M.Base ≤ 2) :
    ∃ y ∈ A, ∃ U ∈ 𝓝 y, EndpointRigid (magneticOrbit ν p) A U := by
  have hu : R.code ∈ codes D C A := ⟨x,⟨hx,hv⟩,R,rfl⟩
  obtain ⟨q,hq,he⟩ := (H.nearby_rank_two_relative M hb hu hd
    (.of_forall (fun y hy => codes_fixed y hy))
    (.of_forall (codes_limit hr hp hs hc hA hne ho hC))).exists
  exact energy_endpoint hr hp hs hc hA ho hq he

end Physical
end UniqueCFT.Report.Radial
end
