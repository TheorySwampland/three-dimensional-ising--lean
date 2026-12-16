module

public import UniqueCFT.Model.Report.Profile.SlotSeries
public import UniqueCFT.Model.Report.Profile.SlotRadius

/-! Short-distance expansion of the physical marked kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (coord transfer input)
open scoped Classical TensorProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {ι : Type*}

local notation "W" => A ⊗[ℝ] (scalarLevel hμ hcf)

local instance (priority := low) slotExpansionGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := low) slotExpansionSpace : NormedSpace ℝ A := inducedSpace A

open Spatial
open Rigidity.Ward (extendSlots)

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (M : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
      P.menu.flip (M.act Cube.negative) ℓ)

include hq hp ho hspin hg hℓ

theorem slot_expansion (i : ι) (m : ℕ) :
    ∃ F : Finset ℝ, ∀ T : Finset ℝ, F ⊆ T →
      ∀ S : Set (Config ι), IsCompact S → S ⊆ (separation ι).region →
      ∀ (v : ι → W) (y : W),
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ s : Vector, 0 < ‖s‖ → ‖s‖ < r →
        ‖markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n
            (extend x (place x i+s)) (extendSlots v y) -
          ∑ e ∈ T, freeSlot G ℓ e x v i
            (channelKernel G e s (scalarIn A hμ hcf (v i)) (scalarIn A hμ hcf y))‖ ≤
              C*‖s‖^m := by
  obtain ⟨F,hF⟩ := slot_series G hq hp (Arc.report_matches B D q) ho hℓ i m
  refine ⟨F,fun T hT S hS hδ v y => ?_⟩
  obtain ⟨r,C,hr,hC,h⟩ := hF T hT S hS hδ v y
  obtain ⟨ρ,hρ,he⟩ := fixed_radius G M hq hp ho hspin hg hℓ i hS hδ
  refine ⟨min r ρ,C,lt_min hr hρ,hC,fun x hx s hs hs' => ?_⟩
  obtain ⟨hr',hρ'⟩ := lt_min_iff.mp hs'
  rw [← he x hx s hs hρ']
  exact h x hx s hs hr'

end UniqueCFT.Report.Profile
end
