module

public import UniqueCFT.Model.Report.Profile.ChannelFlux
public import UniqueCFT.Model.Report.Profile.ChannelExpansion
public import UniqueCFT.Model.Report.Profile.SlotRead
public import UniqueCFT.Model.Report.Profile.SlotExpansion

/-! The scalar flux on a physical family follows from the two lower
Ward laws and the fixed scalar insertion. All channels come from
the same physical many-point system. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (coupling separation radialCut)
open Rigidity.Ward (Position WardLaw Joint Flux annulus generator)
open scoped Classical TensorProduct RealInnerProductSpace

set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)
    (hu : L.state.PosteriorUnique)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)
    (G : L.ArcFamily hμ hcf hL hr b z) {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : L.ArcLaw b z ℓ) (V : Arc.Local A P.menu.A)
    (hv : V = (tableSpin P.menu.flip).baseChange A V)
    (hg : ∀ g, V = (Cube.action.reading L.action.act g).baseChange A V)

local notation "S₃" => A ⊗[ℝ] (scalarLevel hμ hcf)
local notation "K₂" => Profile.markedKernel (Fin 2) ℓ G.pairSection G.pairTransfer n
local notation "K₃" => Profile.markedKernel (Option (Fin 2)) ℓ G.pairSection G.pairTransfer n

include hz hℓ hv hg in
theorem physical_expansion : Profile.legExpansion G V K₂ K₃ := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  have hc := L.arc_code b z hz
  have hn := L.spectral.odd
  have hi := Profile.leg_included G hc he hn L.action hspin hcube V hv hg
  obtain ⟨s,hs⟩ := Profile.slot_expansion G L.action hc he hn hspin hcube hℓ (0 : Fin 2) 0
  let t := insert (3:ℝ) s
  have ht : s ⊆ t := Finset.subset_insert _ _
  refine Profile.legExpansion_of_short G V K₂ K₃ t (Finset.mem_insert_self _ _)
    (fun d x v => Profile.freeSlot G ℓ d x v 0)
    (fun d x v y => Profile.freeSlot_update G ℓ d x v 0 y)
    (fun x hx v y => Profile.freeSlot_scalar G L.action hc he hn hspin hcube hℓ x hx v 0 y) ?_
  intro x hx v
  obtain ⟨ε,C,hε,_,hh⟩ := hs t ht {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    v (Profile.legMark G V)
  refine ⟨ε,C,hε,fun p hp hp' => ?_⟩
  have hh' := hh x (Set.mem_singleton x) p hp hp'
  rw [pow_zero,mul_one] at hh'
  exact (congrArg (fun y : Profile.Frame A hμ hcf 3 =>
    ‖Rigidity.Ward.nearby K₃ (Profile.legMark G V) v 0 x p -
      ∑ d ∈ t, Profile.freeSlot G ℓ d x v 0
        (Profile.channelKernel G d p (Profile.scalarIn A hμ hcf (v 0)) y)‖ ≤ C) hi).mpr hh'

include hu hz hℓ hv hg in
theorem physical_flux {m : ℕ}
    (h₂ : Profile.WardFor (Real.log n) m G.scalarStep K₂)
    (h₃ : Profile.WardFor (Real.log n) m G.scalarStep K₃)
    (hw : Profile.legMark G V = (n:A)^3 • G.pairTransfer (Profile.legMark G V)) :
    let _ := inducedGroup S₃
    let _ := inducedSpace S₃
    ∃ S, Flux (generator (Real.log n) m
      (Arc.markedStep (H := ↥(scalarLevel hμ hcf)) n G.pairTransfer.toLinearMap))
      (annulus radialCut (Profile.scalarKernel G V)) S :=
  L.channel_flux hμ hcf hL hr hu b z hz G hℓ V hv hg
    (L.physical_expansion hμ hcf hL hr b z hz G hℓ V hv hg) h₂ h₃ hw

end UniqueCFT.Report.Radial.CubeChart
end
