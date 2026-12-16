module

public import UniqueCFT.Model.Report.Profile.ChannelLeg
public import UniqueCFT.Analysis.Rigidity.Ward.Contact
import Mathlib.Tactic.FinCases

/-! A uniform two-point collision expansion gives the scalar
insertion test. The outgoing first slot is independent of the
input that occupied it before the collision. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (coupling separation radialCut)
open Rigidity.Ward (Channels Position WardLaw Joint Flux annulus projected TripleExpansion pairAt)
open _root_.UniqueCFT.Report.Profile.Frame (coord transfer output)
open scoped Classical TensorProduct RealInnerProductSpace

set_option maxHeartbeats 1100000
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
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)

local notation "V₃" => Frame A hμ hcf 3
local notation "S₃" => A ⊗[ℝ] (scalarLevel hμ hcf)

open Rigidity.Profile.Short (atPair)
open MeasureTheory

open Rigidity.Ward (nearby pair_valid pair_left)
open Rigidity.Profile (Config)

private theorem replace_pair {Y : Type} (x y z : Y) :
    Function.update ![x,y] 0 z = ![z,y] := by
  funext i
  fin_cases i
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (by decide : (1:Fin 2) ≠ 0) _ _

theorem legExpansion_of_short (V : Arc.Local A P.menu.A)
    (K₂ : Rigidity.Ward.Kernel (Fin 2) S₃ A)
    (K₃ : Rigidity.Ward.Kernel (Option (Fin 2)) S₃ A)
    (s : Finset ℝ) (h₃ : 3 ∈ s) :
    let _ := inducedGroup A
    let _ := inducedSpace A
    ∀ H : ∀ d : ℝ, Config (Fin 2) → (Fin 2 → S₃) → Frame A hμ hcf d →L[ℝ] A,
    (∀ d x v y, H d x (Function.update v 0 y) = H d x v) →
    (∀ x ∈ (separation (Fin 2)).region, ∀ v y,
      H 3 x v (scalarIn A hμ hcf y) = K₂ x (Function.update v 0 y)) →
    (∀ x ∈ (separation (Fin 2)).region, ∀ v : Fin 2 → S₃,
      ∃ ε C : ℝ, 0 < ε ∧ ∀ z : Position, 0 < ‖z‖ → ‖z‖ < ε →
        ‖nearby K₃ (legMark G V) v 0 x z - ∑ d ∈ s, H d x v
          (channelKernel G d z (scalarIn A hμ hcf (v 0)) (output G 3 V))‖ ≤ C) →
    legExpansion G V K₂ K₃ := by
  intro _ _ H hi hpair he
  refine ⟨s,h₃,fun d p u => H d (pairAt p) ![0,u],?_,?_⟩
  · intro p hp v u
    rw [hpair _ (pair_valid hp),replace_pair]
  intro p hp v u
  obtain ⟨ε,C,hε,hc⟩ := he _ (pair_valid hp) ![v,u]
  refine ⟨ε,C,hε,fun z hz hz' => ?_⟩
  have hh := hc z hz hz'
  have hi' (d) : H d (pairAt p) ![v,u] = H d (pairAt p) ![0,u] := by
    rw [← hi d (pairAt p) ![0,u] v,replace_pair]
  simp only [nearby,pair_left,zero_add,hi'] at hh
  rw [←Finset.sum_coe_sort] at hh
  exact hh

end UniqueCFT.Report.Profile
end
