module

public import UniqueCFT.Model.Report.Spatial.Spectral
public import UniqueCFT.Model.Report.Spatial.Sector
public import UniqueCFT.Lattice.Report.Spatial.Orbit

/-! Select the spectral chart while retaining its initial instrument.
The whole realized sequence then belongs to the closed sector for
each simultaneous cube action carried by the selected menu. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Selection Lift _root_.UniqueCFT.Report.Radial
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {ν : CriticalState} {p : NormalizationTest} {J : Type} [Group J] [Fintype J]
    {G : Set LawProfile} {x : LawProfile} {r : ℝ} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {V : Set LawProfile} {δ : ℝ}

private theorem initial_chart (D : Step P n w a) (H : P.Ready n δ) (hn : 1 < n)
    (hG : ∀ s, ∀ W : Allowed P s, P.applicable (s*n) D.slot →
      magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
      |D.parameter s W / W.referenceGain n - 1| ≤ δ)
    (hV : ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m D.slot) :
    ∃ C : Chart P n w a D.slot (D.policy V) V, C.activeGain = D.parameter ∧
      ∃ i h, C.orbit.state 0 = Allowed.initial (i := i) h := by
  obtain ⟨B⟩ := D.block_map
  obtain ⟨m,j,hj⟩ := P.late.exists
  obtain ⟨O,h₀,ho,hp⟩ := H.prioritize (Allowed.initial hj) (D.policy V) (D.policy_close H hG) D.slot
  exact ⟨⟨m,O,hn,ho,hp.uses hn hV,D.parameter,fun _ W => D.policy_eq W,B⟩,rfl,j,hj,h₀⟩

theorem Action.calibrated_trajectory (D₀ : Action J)
    (hD : ∀ j, (D₀.motion j).rigid.pull p.test = p.test)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ Nonempty (MenuAction D₀ P.menu) ∧
      ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
      ∀ w : Weight, w.value^8*(3/4)<1 → ∀ᶠ n : ℕ in atTop, Odd n → ∀ (a : P.menu.A),
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ (∀ Q : MenuAction Cube.action P.menu, ∀ j, C.point j ∈ sector Q w a) ∧
            (∀ s, ∀ W : Allowed P s, P.applicable (s*n) D.slot →
              magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
              |D.parameter s W / W.referenceGain n - 1| ≤ 1/2) ∧
            ∀ y ∈ G ∩ V, ∃ R : Physical D C y, R.Spectral := by
  obtain ⟨ρ,L,_,hρ,hL,P,⟨M⟩,hT,hA,i,V,ho,hx',hi,h⟩ :=
    D₀.stable_calibration hD hs hc hx hr hp
  refine ⟨P,⟨M⟩,hA,i,V,ho,hx',fun w hw => ?_⟩
  have hδ := h (min (1/16) (1/(4*L))) (by positivity)
  filter_upwards [hδ,M.contractive hT hρ hL,eventually_gt_atTop 1,eventually_interior P,
    P.eventually_fit,Physical.eventually_spectral P w hw] with n h₀ h₁ hn hI hF hS hn' a
  obtain ⟨H,hA,_,he⟩ := h₀
  obtain ⟨D,hD',hG,hgap⟩ := he w a
  subst i
  have hcon := h₁ H hA D.slot D.parameter
    (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V) hG hgap
  obtain ⟨C,hC,hinit⟩ := initial_chart D H hn hG hi
  refine ⟨D,C,rfl,fun Q j => ?_,
    fun s W ha hv => (hG s W ha hv).trans hρ,fun y hy => ?_⟩
  · exact (admissible_of_state (C.point_mem j) (Q.orbit_symmetric C.orbit hn' hinit j w a)).mem
  have hv := ho.mem_nhds hy.2
  obtain ⟨u,_,hu,hfix⟩ := C.fixed_state hs hy.1 hv (hc hy.1)
    (C.restarts_of_contraction H (D.policy_close H hG) (by rw [hC]; exact hcon)
      hs hy.1 hv (hc hy.1))
  obtain ⟨b,μ,hμ,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (hc hy.1)
  obtain ⟨Δ,hΔ⟩ := (fixed_iff_scale_covariant hμ).mp (fixed_of_stable hs ⟨b,hμ⟩ hy.1)
  have hs' := Sound.of_slot (D := D) hμ hΔ (hI _) (hF _) (ho.mem_nhds hy.2) hi
    (fun s h' hv W => hA.margin s W _ h' _ (hG s W h' hv)) hcon
  obtain ⟨K,hk,hk',he'⟩ := hs'.exists_fixed
  have heq := C.fixed_code hC hs' hk he' (hu.symm ▸ Set.mem_singleton u) hfix
  exact ⟨⟨μ,Δ,K,rfl,hC,hs',hk,hk',he',hu.trans (congrArg Singleton.singleton heq)⟩,hS hn' _⟩

theorem Action.spectral_trajectory (D₀ : Action J)
    (hD : ∀ j, (D₀.motion j).rigid.pull p.test = p.test)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ Nonempty (MenuAction D₀ P.menu) ∧
      ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
      ∀ w : Weight, w.value^8*(3/4)<1 → ∀ᶠ n : ℕ in atTop, Odd n → ∀ (a : P.menu.A),
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ (∀ Q : MenuAction Cube.action P.menu, ∀ j, C.point j ∈ sector Q w a) ∧
            ∀ y ∈ G ∩ V, ∃ R : Physical D C y, R.Spectral := by
  obtain ⟨P,hM,hA,i,V,ho,hx',h⟩ := D₀.calibrated_trajectory hD hs hc hx hr hp
  refine ⟨P,hM,hA,i,V,ho,hx',fun w hw => ?_⟩
  filter_upwards [h w hw] with n hn ho' a
  obtain ⟨D,C,hi,hp',_,hC⟩ := hn ho' a
  exact ⟨D,C,hi,hp',hC⟩

end UniqueCFT.Report.Spatial
end
