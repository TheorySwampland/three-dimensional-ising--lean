module

public import UniqueCFT.Model.Report.Distinguish
public import UniqueCFT.Selection.ChartBranch

/-! An isolated fixed point of the compact map excludes any different
stable magnetic limit close to the given one. Thus one-dimensional
analytic center spaces need no gradient inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Chart

open Filter Set QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I} {g : Gain P}
    {x : LawProfile} {G V : Set LawProfile} {r : ℝ} {q : Space P.menu.A}
    (C : Chart P n w a i g V)

theorem near_single (h : C.fiber x = {q}) {U : Set (Space P.menu.A)} (hU : U ∈ 𝓝 q) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ closure W, C.fiber y ⊆ U := by
  obtain ⟨L,hL,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨O,hO,ho,hq⟩ := mem_nhds_iff.mp hL
  obtain ⟨B,hB,hl⟩ := C.fiber_late ho (show C.fiber x ⊆ O by
    rw [h]
    exact singleton_subset_iff.mpr hq)
  obtain ⟨B',hB',ho',hx⟩ := mem_nhds_iff.mp hB
  obtain ⟨W,hw,hc',hs⟩ := exists_mem_nhds_isClosed_subset (ho'.mem_nhds hx)
  refine ⟨W,hw,?_⟩
  rintro y hy z ⟨j,hj,hy',hz⟩
  refine hsub (hc.mem_of_tendsto hz ?_)
  have hne := ho'.mem_nhds (hs (show y ∈ W by rwa [hc'.closure_eq] at hy))
  filter_upwards [hj.eventually hl,hy'.eventually hne] with l h₁ h₂
  exact hO (h₁ (hB' h₂))

theorem isolated_endpoint (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hv : V ∈ 𝓝 x) (hf : C.fiber x = {q})
    (hfixed : ∀ y ∈ G ∩ V, ∃ z ∈ C.fiber y, z ∈ C.block.domain ∧ C.block.step z = z)
    (h : Rigidity.Isolated C.block.domain C.block.step q) :
    ∃ W ∈ 𝓝 x, EndpointRigid (magneticOrbit ν p) G W := by
  obtain ⟨W,hW,hw⟩ := C.near_single hf h
  obtain ⟨U,hu,hc',ht⟩ := exists_mem_nhds_isClosed_subset (inter_mem hv hW)
  have hsub : (G ∩ U).Subsingleton := by
    have he (y : LawProfile) (hy : y ∈ G ∩ U) : x = y := by
      obtain ⟨hyV,hyW⟩ := ht hy.2
      obtain ⟨z,hz,ha,hb⟩ := hfixed y ⟨hy.1,hyV⟩
      have he : z = q := hw y (subset_closure hyW) hz ha hb
      exact C.distinguish hr hp hs hc hx hy.1 (hf.symm ▸ mem_singleton q) (he ▸ hz)
    exact fun y hy z hz => (he y hy).symm.trans (he z hz)
  refine ⟨U,hu,?_⟩
  intro a b y z hy hz _ hab ha hb
  exact hsub ⟨hy,hc'.mem_of_tendsto ha (hab.mono fun _ hj =>
      hj.2 _ (left_mem_Icc.mpr hj.1))⟩
    ⟨hz,hc'.mem_of_tendsto hb (hab.mono fun _ hj =>
      hj.2 _ (right_mem_Icc.mpr hj.1))⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem rank_one_endpoint (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hv : V ∈ 𝓝 x) (hf : C.fiber x = {q})
    (hfixed : ∀ y ∈ G ∩ V, ∃ z ∈ C.fiber y, z ∈ C.block.domain ∧ C.block.step z = z)
    {T : Space P.menu.A → Space P.menu.A} (M : Rigidity.Germ T q)
    (hu : ∀ᶠ y in 𝓝 q, y ∈ C.block.domain → T y = C.block.step y)
    (h₁ : Module.finrank ℝ M.Base ≤ 1) (ha : AnalyticAt ℝ M.drift 0) :
    ∃ W ∈ 𝓝 x, EndpointRigid (magneticOrbit ν p) G W := by
  rcases M.rank_one hu h₁ ha with he|hi
  · exact C.endpoint hv hr hp hs hc hf he
  · exact C.isolated_endpoint hr hp hs hc hx hv hf hfixed hi

end UniqueCFT.Report.Radial.Chart
end
