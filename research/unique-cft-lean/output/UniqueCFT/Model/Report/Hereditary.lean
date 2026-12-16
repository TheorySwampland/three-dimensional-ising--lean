module

public import UniqueCFT.Model.Report.PhysicalSubset
public import UniqueCFT.Selection.Hereditary

/-! A common physical chart around a single point of each
non-isolated subfamily suffices for hereditary endpoint rigidity.
The other case has an isolating closed ball in the original metric. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Physical

open Filter Set Metric QFTModel.Ising3D Selection Rigidity
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000

private theorem isolated_endpoint {X : Type*} [MetricSpace X] {Y : ℝ → X} {S : Set X}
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

variable {ν : CriticalState} {p : NormalizationTest} {G : Set LawProfile} {r : ℝ}

theorem hereditary (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (h : ∀ x ∈ G, ∃ (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A)
      (D : Step P n w a) (V : Set LawProfile)
      (C : Chart P n w a D.slot (D.policy V) V) (R : Physical D C x)
      (H : AnalyticChart D (C.asBlock R.active) R.code)
      (M : Germ H.R H.x) (F : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ G ∩ V, Nonempty (Physical D C y)) ∧
      Relative F M.drift ∧ Module.finrank ℝ M.Base ≤ 2) :
    HereditaryRigidity (magneticOrbit ν p) G := by
  intro A hA hne
  by_cases ht : ∀ z ∈ A, ∃ᶠ y in 𝓝 z, y ∈ A ∧ y ≠ z
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨P,n,w,a,D,V,C,R,H,M,F,ho,hv,hC,hf,hd⟩ := h x (hA hx)
    exact subset_endpoint hr hp hs hc hA ht hx ho hv hC R H M hf hd
  obtain ⟨x,hn⟩ := not_forall.mp ht
  obtain ⟨hx,hn⟩ := not_forall.mp hn
  exact ⟨x,hx,isolated_endpoint hn⟩

theorem hereditary_reciprocal (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (h : ∀ x ∈ G, ∃ (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A)
      (D : Step P n w a) (V : Set LawProfile)
      (C : Chart P n w a D.slot (D.policy V) V) (R : Physical D C x)
      (H : AnalyticChart D (C.asBlock R.active) R.code)
      (M : Germ H.R H.x) (F : M.Base → H.E →L[ℝ] H.E →L[ℝ] ℝ),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ G ∩ V, Nonempty (Physical D C y)) ∧
      M.Reciprocal F ∧ Module.finrank ℝ M.Base ≤ 2) :
    HereditaryRigidity (magneticOrbit ν p) G := by
  apply hereditary hr hp hs hc
  intro x hx
  obtain ⟨P,n,w,a,D,V,C,R,H,M,F,ho,hv,hC,hf,hd⟩ := h x hx
  exact ⟨P,n,w,a,D,V,C,R,H,M,M.pairing F,ho,hv,hC,M.relative H.analytic hf,hd⟩

end UniqueCFT.Report.Radial.Physical
end
