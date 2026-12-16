module

public import UniqueCFT.Model.Report.CalibratedOrbit
public import UniqueCFT.Model.Report.Gauge.Stable

/-! The same local analytic dynamical system has a unique limiting
code over each stable magnetic tangent in the neighborhood. All
parameters, the active slot and the strict admissibility margin are
chosen using the critical lattice state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D Filter Set Selection Restart
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {G : Set LawProfile}
    {x : LawProfile} {r : ℝ}

theorem calibrated_neighborhood (hs : StableOn (magneticOrbit ν p) G)
    (hc : G ⊆ clusterSet (magneticOrbit ν p)) (hx : x ∈ G) (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Marker P) ∧ ∃ (i : P.menu.I) (V : Set LawProfile),
      IsOpen V ∧ x ∈ V ∧
      (∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m i) ∧
      ∀ᶠ n : ℕ in atTop, ∀ (w : Weight) (a : P.menu.A),
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ C.activeGain = D.parameter ∧
          Contractive P n D.slot D.parameter (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V) ∧
          (∀ s, P.applicable (s*n) D.slot → magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
            ∀ W : Allowed P s, W.error n D.slot (D.parameter s W) ≤ P.menu.slack/2) ∧
          ∀ y ∈ G ∩ V, ∃ q ∈ C.block.domain, C.fiber y = {q} ∧ C.block.step q = q := by
  obtain ⟨ρ,L,_,hρ,hL,P,⟨M⟩,hT,i,V,ho,hx',hi,h⟩ := Gauge.stable_step hs hc hx hr hp
  refine ⟨P,⟨M⟩,i,V,ho,hx',hi,?_⟩
  filter_upwards [h,M.contractive hT hρ hL,eventually_gt_atTop 1] with n h₀ h₁ hn w a
  obtain ⟨H,hA,_,he⟩ := h₀
  obtain ⟨D,hD,hG,hgap⟩ := he w a
  subst i
  have hcon := h₁ H hA D.slot D.parameter
    (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V) hG hgap
  obtain ⟨C,hC,hf⟩ := D.fixed_chart H hn hG hi hcon hs hc ho
  exact ⟨D,C,rfl,hC,hcon,fun s hu hv W => hA.margin s W _ hu _ (hG s W hu hv),hf⟩

end UniqueCFT.Report.Radial
end
