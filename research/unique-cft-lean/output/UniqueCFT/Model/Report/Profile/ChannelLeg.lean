module

public import UniqueCFT.Model.Report.Profile.ChannelLevel
public import UniqueCFT.Model.Report.Profile.ChannelPair
public import UniqueCFT.Model.Report.Profile.ScalarValue
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Evaluation

/-! Read the short-distance two-leg expansion in the physical scalar
frame. The shell projection is applied after the full level-three
kernel has been integrated. -/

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

variable (V : Arc.Local A P.menu.A)

def legKernel (z : Position) :
    let _ := inducedGroup S₃
    let _ := inducedSpace S₃
    S₃ →L[ℝ] V₃ :=
  let _ := inducedGroup S₃
  let _ := inducedSpace S₃
  ((threeKernel G z).flip (output G 3 V)).comp (scalarIn A hμ hcf)

def legMark : S₃ := levelProject hμ hcf A 3 ((G.marker 3).L V)

def legExpansion (K₂ : Rigidity.Ward.Kernel (Fin 2) S₃ A)
    (K₃ : Rigidity.Ward.Kernel (Option (Fin 2)) S₃ A) : Prop :=
  let _ := inducedGroup A
  let _ := inducedSpace A
  ∃ (s : Finset ℝ) (_ : 3 ∈ s)
    (H : ∀ d : ℝ, Position → S₃ → Frame A hμ hcf d →L[ℝ] A),
    (∀ p, p ≠ 0 → ∀ v u, H 3 p u (scalarIn A hμ hcf v) = K₂ (pairAt p) ![v,u]) ∧
    TripleExpansion (W := fun i : ↥s => V₃ →L[ℝ] V₃ →L[ℝ] Frame A hμ hcf i.val)
      K₃ (legMark G V) (fun i => channelKernel G i.val)
      (fun i p v u => (H i.val p u).comp (atPair (scalarIn A hμ hcf v) (output G 3 V)))

include hq hc ht ho in
theorem channel_leg (K₂ : Rigidity.Ward.Kernel (Fin 2) S₃ A)
    (K₃ : Rigidity.Ward.Kernel (Option (Fin 2)) S₃ A)
    (hsep : ∀ x y, (∀ u, K₂ (pairAt unitPoint) ![x,u] = K₂ (pairAt unitPoint) ![y,u]) → x = y)
    (hex : legExpansion G V K₂ K₃)
    (hshell : ∀ v t, scalarIn A hμ hcf
      (scalarOut A hμ hcf (annulus radialCut (fun z => legKernel G V z v) t)) =
      annulus radialCut (fun z => legKernel G V z v) t) :
    let _ := inducedGroup S₃
    let _ := inducedSpace S₃
    let _ := inducedGroup A
    let _ := inducedSpace A
    ∀ δ : S₃ →L[ℝ] S₃, WardLaw δ K₂ →
      (∀ y ∈ (separation (Fin 2)).region, Joint K₂ y) →
      WardLaw δ K₃ → (∀ y ∈ (separation (Option (Fin 2))).region, Joint K₃ y) →
      δ (legMark G V) = 0 →
      Flux δ (annulus radialCut (scalarKernel G V))
        (∫ z, fderiv ℝ radialCut z (-z) • scalarKernel G V z) := by
  let _ := inducedGroup S₃
  let _ := inducedSpace S₃
  let _ := inducedComplete S₃
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedComplete A
  let _ := FiniteDimensional.completeSpace ℝ V₃
  intro _ _ _ _ δ h₂ hs₂ h₃ hs₃ hv
  obtain ⟨s,h₃',H,hi,hx⟩ := hex
  exact (actualChannels G hq hc ht ho s h₃').flux (E := S₃) (F := V₃) (V := A)
    (D := δ) (K := K₂) (K' := K₃) (w := legMark G V)
    (H := H 3) (g := legKernel G V) (I := scalarIn A hμ hcf) (P := scalarOut A hμ hcf)
    (p := unitPoint) Rigidity.Profile.radialCut_cutoff (legKernel_continuous G hq hc ht ho V)
    h₂ hs₂ h₃ hs₃ hv hx unitPoint_ne hsep hi hshell (fun _ _ _ _ _ _ => rfl)

end UniqueCFT.Report.Profile
end
