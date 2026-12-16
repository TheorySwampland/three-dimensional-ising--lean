module

public import UniqueCFT.Model.Report.Profile.Contact
public import UniqueCFT.Model.Report.Profile.SlotRead
public import UniqueCFT.Model.Report.Null.PairRegular
public import UniqueCFT.Model.Report.Null.PairMany

/-! Contact values and boundary terms at arbitrary arity for the
actual stationary marking and its centered scalar insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (Config separation radialCut radialCut_cutoff)
open Rigidity.Ward (Kernel Position Traces annulus RegularKernel Slots LocalExpansion nearby Contact Flux)
open scoped Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Lift.Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {c : Base B}
    {q : B ⊗[ℝ] Space P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Lift.Local K R} {hr : R < 1/2} {hn : 1 < n}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q (Arc.report c D q))
    (hq : Resampling.realPart c q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (M : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hact : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)
local notation "E" => Frame B hμ hcf 3


variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {ℓ : Arc.Local B P.menu.A →ₗ[B] B}
    (hℓ : StationaryLaw c w a q (Arc.Posterior.reverse w a q (Arc.report c D q))
      P.menu.flip (M.act Cube.negative) ℓ)
    (V : Arc.Local B P.menu.A)
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hG : ∀ g, V = (Cube.action.reading M.act g).baseChange B V)

include hq hc ho hspin hact hℓ hflip hG

theorem contact_marked :
    let _ := inducedGroup W
    let _ := inducedSpace W
    let _ := inducedGroup B
    let _ := inducedSpace B
    (∀ i : ι, ∃ s : Finset ℝ, ∀ t : Finset ℝ, s ⊆ t →
      ∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ (v : ι → W) (y : W), ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ T,
        ∀ z : Position, 0 < ‖z‖ → ‖z‖ < r →
          ‖nearby (markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n) y v i x z -
            ∑ d ∈ t, freeSlot G ℓ d x v i
              (channelKernel G d z (scalarIn B hμ hcf (v i)) (scalarIn B hμ hcf y))‖ ≤
              C*‖z‖^0) →
    ∀ D₀ S : W →L[ℝ] W, Flux D₀ (annulus radialCut (scalarKernel G V)) S →
      ∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ v i, Contact T radialCut (n:ℝ)⁻¹ D₀ S (annulus radialCut (scalarKernel G V))
        (markedKernel ι ℓ G.pairSection G.pairTransfer n)
        (markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n)
        (levelProject hμ hcf B 3 ((G.marker 3).L V)) v i := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  let _ := inducedGroup B
  let _ := inducedSpace B
  let _ := inducedComplete B
  intro _ _ _ _ hex D₀ S hflux T hT hδ v i
  let y := levelProject hμ hcf B 3 ((G.marker 3).L V)
  have hy : Frame.output G 3 V = scalarIn B hμ hcf y :=
    output_scalar G M ho hc hspin hact
      (critical_solved hq hc (Arc.report_matches c D q) ho hs hk hf) V hflip hG
  obtain ⟨s,hs'⟩ := hex i
  let t := insert (3:ℝ) s
  have ht : (3:ℝ) ∈ t := Finset.mem_insert_self _ _
  have he := hs' t (Finset.subset_insert _ _) T hT hδ v y
  have h₁ := G.pair_regular (ι := ι) M hq hc ho hspin hact hℓ
  let U := fun e x => freeSlot G ℓ e x v i
  refine contact_of_short (K₀ := markedKernel ι ℓ G.pairSection G.pairTransfer n)
    G hq hc ho M hspin hact V y hy hT hδ h₁ t ht v i U
    (fun x hx u => freeSlot_scalar G M hq hc ho hspin hact hℓ x (hδ hx) v i u) ?_
    (fun x hx => (G.pair_joint M hq hc ho hspin hact hℓ x (hδ hx)).toSlots) D₀ S hflux
  rw [hy]
  simp only [pow_zero,mul_one] at he
  exact he

end UniqueCFT.Report.Profile
end
