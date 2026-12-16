module

public import UniqueCFT.Model.Report.Profile.Levels
public import UniqueCFT.Analysis.Rigidity.Ward.ChannelFlux
public import UniqueCFT.Analysis.Rigidity.Profile.RadialCut
public import UniqueCFT.Conformal.Radial.ScalarLevel

/-! The discrete scaling law of every actual two-leg level kernel.
The channel family is indexed by the output energies occurring in
the short-distance expansion. Only energy three is resonant. -/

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

def channelKernel (d : ℝ) : Position → V₃ →L[ℝ] V₃ →L[ℝ] Frame A hμ hcf d :=
  Rigidity.Profile.kernel (V := V₃ →L[ℝ] V₃ →L[ℝ] Frame A hμ hcf d)
    n (coupling (transfer G 3) (transfer G 3) (transfer G d)) (levelPair G 3 3 d)

def actualChannels (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n) (s : Finset ℝ) (h₃ : 3 ∈ s) :
    Channels (W := fun i : ↥s => V₃ →L[ℝ] V₃ →L[ℝ] Frame A hμ hcf i.val)
      (⟨3,h₃⟩ : ↥s) (fun i => channelKernel G i.val) := by
  letI : ∀ i : ↥s, CompleteSpace (Frame A hμ hcf i.val) :=
    fun i => FiniteDimensional.completeSpace ℝ _
  exact threeChannels (d := fun i : ↥s => i.val) (b := n) (m := B.order)
    (V := V₃) (W := V₃) (Z := fun i : ↥s => Frame A hμ hcf i.val)
    (U := transfer G 3) (E := transfer G 3) (F := fun i => transfer G i.val)
    (f := fun i => levelPair G 3 3 i.val)
    (fun i => critical_pair G hq hc ht ho 3 3 i.val)
    (fun _ => ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩) (Frame.nilpotent G 3) (Frame.nilpotent G 3)
    (fun i => Frame.nilpotent G i.val)

include hq hc ht ho in
theorem channel_continuous (d : ℝ) :
    ContinuousOn (channelKernel G d) {z | z ≠ 0} := by
  let _ := FiniteDimensional.completeSpace ℝ (Frame A hμ hcf d)
  exact (critical_pair G hq hc ht ho 3 3 d).smooth.continuousOn.mono
    (show {z | z ≠ 0} ⊆ (Rigidity.Profile.radial (Fin 3)).region from
      fun _ hz => norm_pos_iff.mpr hz)

end UniqueCFT.Report.Profile
end
