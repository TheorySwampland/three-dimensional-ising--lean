module

public import UniqueCFT.Model.Report.Profile.ChannelLevel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The extra dilation factor from an odd shell moment changes the
resonant output energy from three to two. -/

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

private theorem moment_ratio {m : ℕ} (hm : 2 ≤ m) (d : ℝ)
    (h : (m:ℝ)⁻¹ * (((m:ℝ)⁻¹)^3 * (Real.exp (-Real.log m*d) *
      (Real.exp (-Real.log m*3))⁻¹ * (Real.exp (-Real.log m*3))⁻¹)) = 1) : d = 2 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from lt_of_lt_of_le (by decide) hm)
  have he := (channel_ratio hm (d+1)).mp (by
    rw [mul_add,mul_one,Real.exp_add,Real.exp_neg (Real.log m),Real.exp_log hp]
    rw [← h]
    ring)
  linarith

theorem actualChannels_ratio (s : Finset ℝ) (h₃ : 3 ∈ s) (e : ↥s) :
    let c := actualChannels G hq hc ht ho s h₃
    c.r * (c.r^3 * c.q e) = 1 → e.val = 2 :=
  moment_ratio hn e.val

theorem actualChannels_scale (s : Finset ℝ) (h₃ : 3 ∈ s) :
    (actualChannels G hq hc ht ho s h₃).r = (n:ℝ)⁻¹ := rfl

end UniqueCFT.Report.Profile
end
