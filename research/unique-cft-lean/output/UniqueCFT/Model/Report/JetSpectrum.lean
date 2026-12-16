module

public import UniqueCFT.Model.Report.Linearization
public import UniqueCFT.Model.Report.JetExistence

/-! One choice of a microscope works for every stable tangent in
a neighborhood. All the analytic derivatives in its coordinates refer
to the very same block law as the radial splitting. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter QFTModel.Ising3D Selection Rigidity
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest}
    {G : Set LawProfile} {x : LawProfile} {r : ℝ}

theorem Weight.small {r : ℝ} (hr : 1 < r) :
    ∃ w : Weight, w.value < r ∧ w.value^8*(3/4)<1 := by
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hr (show 1 < (101:ℝ)/100 by norm_num))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  refine ⟨⟨t,ht,by linarith⟩,h₁,?_⟩
  change t^8*(3/4)<1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_lt_one.trans ht).le h₂.le 8) (by norm_num)) (by norm_num)

theorem jet_neighborhood (hJ : ∀ P : Protocol ν p, Polymer.JetCharts P)
    (hs : StableOn (magneticOrbit ν p) G)
    (hc : G ⊆ clusterSet (magneticOrbit ν p)) (hx : x ∈ G) (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ ∃ (i : P.menu.I) (V : Set LawProfile)
      (w : Weight), IsOpen V ∧ x ∈ V ∧ w.value^8*(3/4)<1 ∧
      ∀ᶠ n : ℕ in atTop, Odd n → ∀ a : P.menu.A,
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ ∀ y ∈ G ∩ V, Nonempty (Linearization D C y) := by
  obtain ⟨P,hM,i,V,ho,hv,h⟩ := spectral_neighborhood hs hc hx hr hp
  obtain ⟨t,ht,N,hN⟩ := hJ P
  obtain ⟨w,hw,hw'⟩ := Weight.small ht
  refine ⟨P,hM,i,V,w,ho,hv,hw',?_⟩
  filter_upwards [h w hw',eventually_ge_atTop N] with n hn hge he a
  obtain ⟨D,C,hi,hC⟩ := hn he a
  refine ⟨D,C,hi,fun y hy => ?_⟩
  obtain ⟨R,hR⟩ := hC y hy
  obtain ⟨H⟩ := hN n hge he w hw hw' a D (C.asBlock R.active) R.code R.mem
  exact Linearization.exists_of_chart hR H

theorem local_linearization (hJ : ∀ P : Protocol ν p, Polymer.JetCharts P)
    (hs : StableOn (magneticOrbit ν p) G)
    (hc : G ⊆ clusterSet (magneticOrbit ν p)) (hx : x ∈ G) (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A) (D : Step P n w a)
      (V : Set LawProfile) (C : Chart P n w a D.slot (D.policy V) V),
      IsOpen V ∧ x ∈ V ∧ ∀ y ∈ G ∩ V, Nonempty (Linearization D C y) := by
  obtain ⟨P,_,i,V,w,ho,hv,_,h⟩ := jet_neighborhood hJ hs hc hx hr hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨a⟩ := ((P.menu.rule i).sensor.read 0).nonempty
  obtain ⟨D,C,_,hC⟩ := hN (2*N+1) (by omega) ⟨N,rfl⟩ a
  exact ⟨P,_,w,a,D,V,C,ho,hv,hC⟩

end UniqueCFT.Report.Radial
end
