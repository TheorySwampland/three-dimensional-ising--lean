module

public import UniqueCFT.Model.Report.Spatial.Stable
public import UniqueCFT.Model.Report.Physical
public import UniqueCFT.Lattice.Report.Spatial.Fixed

/-! The analytic chart and the concrete fixed magnetic kernel are
selected for one and the same symmetric protocol. At odd block size
all the spatial symmetries hold simultaneously on the physical kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Selection MeasureTheory Lift _root_.UniqueCFT.Report.Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {G : Set LawProfile} {r : ℝ}
    {x : LawProfile} {J : Type} [Group J] [Fintype J] (D₀ : Action J)

theorem Action.physical_neighborhood (hD : ∀ j, (D₀.motion j).rigid.pull p.test = p.test)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ Nonempty (MenuAction D₀ P.menu) ∧
      ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
      ∀ᶠ n : ℕ in atTop, ∀ (w : Weight) (a : P.menu.A),
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ ∀ y ∈ G ∩ V, Nonempty (Physical D C y) := by
  obtain ⟨ρ,L,_,hρ,hL,P,⟨M⟩,hT,hA,i,V,ho,hx',hi,h⟩ :=
    D₀.stable_calibration hD hs hc hx hr hp
  refine ⟨P,⟨M⟩,hA,i,V,ho,hx',?_⟩
  have hδ := h (min (1/16) (1/(4*L))) (by positivity)
  filter_upwards [hδ,M.contractive hT hρ hL,eventually_gt_atTop 1,eventually_interior P,
    P.eventually_fit] with n h₀ h₁ hn hI hF w a
  obtain ⟨H,hA,_,he⟩ := h₀
  obtain ⟨D,hD',hG,hgap⟩ := he w a
  subst i
  have hcon := h₁ H hA D.slot D.parameter
    (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V) hG hgap
  obtain ⟨C,hC,hf⟩ := D.fixed_chart H hn hG hi hcon hs hc ho
  refine ⟨D,C,rfl,?_⟩
  intro y hy
  obtain ⟨u,_,hu,hfix⟩ := hf y hy
  obtain ⟨b,μ,hμ,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (hc hy.1)
  obtain ⟨Δ,hΔ⟩ := (fixed_iff_scale_covariant hμ).mp (fixed_of_stable hs ⟨b,hμ⟩ hy.1)
  have hS := Sound.of_slot (D := D) hμ hΔ (hI _) (hF _) (ho.mem_nhds hy.2) hi
    (fun s h' hv W => hA.margin s W _ h' _ (hG s W h' hv)) hcon
  obtain ⟨K,hk,hk',he'⟩ := hS.exists_fixed
  have heq := C.fixed_code hC hS hk he' (hu.symm ▸ Set.mem_singleton u) hfix
  exact ⟨⟨μ,Δ,K,rfl,hC,hS,hk,hk',he',hu.trans (congrArg Singleton.singleton heq)⟩⟩

variable {D₀} {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {V : Set LawProfile} {g : Gain P} {C : Chart P n w a D.slot g V}

theorem MenuAction.physical (q : MenuAction D₀ P.menu) (R : Physical D C x)
    (hn : Odd n) :
    ∀ᵐ X ∂R.μ.toMeasure, ∀ j b, (R.K ((D₀.motion j).rigid.sample X)).mass (q.act j b) =
      (R.K X).mass b :=
  ae_all_iff.mpr fun j => (q.symmetric j).fixed hn R.sound R.eligible R.stationary

theorem MenuAction.inversion (q : MenuAction D₀ P.menu) (R : Physical D C x)
    (hn : Odd n) :
    ∃ ι : Equiv.Perm P.menu.A, Function.Commute ι P.menu.flip ∧
      (∀ b, P.menu.mark (ι b) = P.menu.mark b) ∧
      ∀ᵐ X ∂R.μ.toMeasure, ∀ b, (R.K (Spatial.central.sample X)).mass (ι b) = (R.K X).mass b := by
  obtain ⟨j,hj⟩ := D₀.inv
  refine ⟨q.act j,q.flip j,q.mark j,?_⟩
  have h := (q.symmetric j).fixed hn R.sound R.eligible R.stationary
  rw [hj] at h
  exact h

end UniqueCFT.Report.Spatial
end
