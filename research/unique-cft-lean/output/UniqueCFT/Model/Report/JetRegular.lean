module

public import UniqueCFT.Model.Report.Hereditary
public import UniqueCFT.Selection.ChartRegular
public import UniqueCFT.Model.Report.JetSpectrum

/-! The physical input is used at just one linearization. A regular
point of each family of drift zeros suffices for endpoint rigidity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter Set Metric QFTModel.Ising3D Selection Rigidity
open scoped Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter} {q : Space P.menu.A}
    (H : AnalyticChart D B q) (M : Germ H.R H.x)
    {A : Set (Space P.menu.A)}

theorem AnalyticChart.regular_nearby {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}
    (hB : Relative G M.drift)
    (h : ContractsOnZeros M.drift) (hq : q ∈ A)
    (ha : ∀ᶠ x in 𝓝 q, x ∈ A → x ∈ B.domain ∧ B.step x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ EnergyAt B.domain B.step x := by
  let S := H.K ∩ H.J ⁻¹' A
  have ht : Tendsto H.J (𝓝 H.x) (𝓝 q) := by
    simpa only [H.point] using H.J.continuous.tendsto H.x
  have hf : ∀ᶠ x in 𝓝 H.x, x ∈ S → H.R x = x := by
    filter_upwards [H.agree,ht.eventually ha] with x hg hx hs
    obtain ⟨hd,he⟩ := hx hs.2
    exact H.injective ((hg hs.1 hd).2.trans he)
  have hp : ∀ᶠ x in 𝓝 H.x, x ∈ S → ∃ᶠ y in 𝓝 x, y ∈ S ∧ y ≠ x := by
    filter_upwards [ht.eventually hne,ht.eventually (eventually_eventually_nhds.mpr ha)]
      with x hx he hs
    rw [frequently_iff_forall_eventually_exists_and]
    intro Q hQ
    obtain ⟨_,⟨hy,hn⟩,hd,hu⟩ := ((hx hs.2).and_eventually
      (he.and (eventually_embedded H.injective H.compact hQ))).exists
    obtain ⟨z,hz,rfl⟩ := H.cover (hd hy).1
    exact ⟨z,⟨⟨hz,hy⟩,fun h => hn (congrArg H.J h)⟩,hu z hz rfl⟩
  apply ht.frequently
  apply ((M.regular_nearby H.analytic h (A := S)
      ⟨H.mem, show H.J H.x ∈ A from H.point.symm ▸ hq⟩ hf hp).and_eventually
    ((H.near M hB).and (ht.eventually ha))).mono
  rintro x ⟨⟨hx,hc⟩,he,ha'⟩
  exact ⟨hx.2,he hx.1 (ha' hx.2).1 (ha' hx.2).2 hc⟩

private theorem isolated_in_subset {X : Type*} [MetricSpace X] {Y : ℝ → X} {S : Set X}
    {x : X} (h : ¬∃ᶠ y in 𝓝 x, y ∈ S ∧ y ≠ x) :
    ∃ U ∈ 𝓝 x, EndpointRigid Y S U := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (not_frequently.mp h)
  refine ⟨closedBall x r,closedBall_mem_nhds _ hr,?_⟩
  intro a b y z hy hz _ ht h₁ h₂
  have hm : y ∈ closedBall x r := isClosed_closedBall.mem_of_tendsto h₁
    (ht.mono fun _ h => h.2 _ (left_mem_Icc.mpr h.1))
  have hn : z ∈ closedBall x r := isClosed_closedBall.mem_of_tendsto h₂
    (ht.mono fun _ h => h.2 _ (right_mem_Icc.mpr h.1))
  exact (not_ne_iff.mp fun he => hs hm ⟨hy,he⟩).trans
    (not_ne_iff.mp fun he => hs hn ⟨hz,he⟩).symm

variable {G : Set LawProfile} {r : ℝ}

def Regular {V : Set LawProfile} {g : Gain P} {C : Chart P n w a D.slot g V}
    {x : LawProfile} (L : Linearization D C x) : Prop :=
  (∃ F, Relative F L.germ.drift) ∧ ContractsOnZeros L.germ.drift

theorem hereditary_of_regular (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hJ : ∀ P : Protocol ν p, Polymer.JetCharts P)
    (h : ∀ {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
      {V : Set LawProfile} {C : Chart P n w a D.slot (D.policy V) V}
      {x : LawProfile}, x ∈ G → ∀ L : Linearization D C x, Regular L) :
    HereditaryRigidity (magneticOrbit ν p) G := by
  intro A hA hne
  by_cases ht : ∀ z ∈ A, ∃ᶠ y in 𝓝 z, y ∈ A ∧ y ≠ z
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨P,n,w,a,D,V,C,ho,hv,hL⟩ := local_linearization hJ hs hc (hA hx) hr hp
    obtain ⟨L⟩ := hL x ⟨hA hx,hv⟩
    obtain ⟨⟨F,hF⟩,hreg⟩ := h (hA hx) L
    have hu : L.state.code ∈ Physical.codes D C A := ⟨x,⟨hx,hv⟩,L.state,rfl⟩
    have hC : ∀ y ∈ G ∩ V, Nonempty (Physical D C y) := fun y hy =>
      (hL y hy).map Linearization.state
    obtain ⟨q,hq,he⟩ := (L.chart.toAnalyticChart.regular_nearby L.germ hF hreg hu
      (.of_forall fun y hy => Physical.codes_fixed y hy)
      (.of_forall (Physical.codes_limit hr hp hs hc hA ht ho hC))).exists
    exact Physical.energy_endpoint hr hp hs hc hA ho hq he
  obtain ⟨x,hn⟩ := not_forall.mp ht
  obtain ⟨hx,hn⟩ := not_forall.mp hn
  exact ⟨x,hx,isolated_in_subset hn⟩

end UniqueCFT.Report.Radial
end
