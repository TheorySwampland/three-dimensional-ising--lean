module

public import UniqueCFT.Model.Report.Energy
public import UniqueCFT.Lattice.Report.Restart.Orbit

/-! Every stable magnetic tangent supplies an actual compact block
map and a fixed code in its domain. The orbit has a unique limiting
code above every stable tangent in the neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter Set QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I}
    {x : LawProfile} {G V : Set LawProfile} {r : ℝ}

abbrev MeasuredChart (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A)
    (i : P.menu.I) (V : Set LawProfile) :=
  Chart P n w a i (fun _ W => W.secondGain n) V

theorem fixed_neighborhood (M : Restart.Marker P) (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) :
    ∃ (i : P.menu.I) (V : Set LawProfile) (B : ℝ), IsOpen V ∧ x ∈ V ∧ 0 < B ∧
      ∀ᶠ n in atTop, ∃ D : P.Measured n, D.high = B ∧ ∀ (w : Weight) (a : P.menu.A),
        ∃ C : MeasuredChart P n w a i V, ∀ y ∈ G ∩ V,
          ∃ q ∈ C.block.domain, C.fiber y = {q} ∧ C.block.step q = q := by
  obtain ⟨i,V,B,ho,hv,hb,h⟩ := Chart.measured P (hc hx) hr hp
  refine ⟨i,V,B,ho,hv,hb,?_⟩
  filter_upwards [h,M.measured_orbit hr hp] with n h₁ h₂
  obtain ⟨D,hD,hh⟩ := h₁
  refine ⟨D,hD,?_⟩
  intro w a
  obtain ⟨C⟩ := hh w a
  exact ⟨C,fun _ hy => C.measured_fixed D (h₂ w a) hs hy.1 (ho.mem_nhds hy.2) (hc hy.1)⟩

/-- Late magnetic observations close to a stable tangent lie near a
single fixed code. The choices of active slot and scale ratio have
already been made on the lattice. -/
structure FixedChart (ν : CriticalState) (p : NormalizationTest) (x : LawProfile) where
  P : Protocol ν p
  marker : Restart.Marker P
  n : ℕ
  measured : P.Measured n
  w : Weight
  anchor : P.menu.A
  slot : P.menu.I
  V : Set LawProfile
  active : V ∈ 𝓝 x
  C : MeasuredChart P n w anchor slot V
  q : Space P.menu.A
  admissible : q ∈ C.block.domain
  single : C.fiber x = {q}
  fixed : C.block.step q = q

theorem exists_fixed_chart (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (w : Weight) (N : ℕ) :
    ∃ D : FixedChart ν p x, D.w = w ∧ N ≤ D.n := by
  obtain ⟨P,⟨M⟩⟩ := Restart.exists_marker ν p
  obtain ⟨i,V,B,ho,hv,_,h⟩ := fixed_neighborhood M hr hp hs hc hx
  obtain ⟨n,hn,D,_,hh⟩ := ((eventually_ge_atTop N).and h).exists
  obtain ⟨a⟩ := ((P.menu.rule i).law 0).nonempty
  obtain ⟨C,hC⟩ := hh w a
  obtain ⟨q,hq,hf,hu⟩ := hC x ⟨hx,hv⟩
  exact ⟨⟨P,M,n,D,w,a,i,V,ho.mem_nhds hv,C,q,hq,hf,hu⟩,rfl,hn⟩

theorem rigidity_of_energy (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (he : ∀ x ∈ G, ∃ D : FixedChart ν p x, EnergyAt D.C.block.domain D.C.block.step D.q) :
    LocalRigidity (magneticOrbit ν p) G := by
  intro y hy
  obtain ⟨D,hD⟩ := he y hy
  exact D.C.endpoint D.active hr hp hs hc D.single hD

end UniqueCFT.Report.Radial
end
