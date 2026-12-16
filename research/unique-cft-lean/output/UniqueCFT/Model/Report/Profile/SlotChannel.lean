module

public import UniqueCFT.Model.Report.Profile.FreeSlot
public import UniqueCFT.Model.Report.Profile.ChannelLevel

/-! The binary channel and the untouched arguments in a collision
use the same level coordinates as the original many-point kernel. -/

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


open Short (back)

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

local notation "V₃" => Frame A hμ hcf 3

private theorem shifted_back {d t : ℝ} (he : d = t) (x : Frame A hμ hcf d) (k : ℕ) :
    input G t (back (transfer G t) k (frameShift A hμ hcf he x)) =
      input G d (back (transfer G d) k x) := by
  subst t
  rfl

private theorem shifted_pair (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    {e t : ℝ} (he : e = t) :
    Scheme (V := V₃ →L[ℝ] V₃ →L[ℝ] Frame A hμ hcf t)
      n (Rigidity.Profile.radial (Fin 3)) (coupling (transfer G 3) (transfer G 3) (transfer G t))
      (table (H := ↥(level hcf.1 e)) (G.marker e).L
        ((coord A hμ hcf e).symm.trans (frameShift A hμ hcf he).toLinearEquiv).toLinearMap
        (input G 3) (input G 3)) := by
  subst t
  exact critical_pair G hq hp ht ho 3 3 e

private theorem shifted_kernel {e t : ℝ} (he : e = t) (z : Vector) (a b : V₃) :
    Rigidity.Profile.kernel (V := V₃ →L[ℝ] V₃ →L[ℝ] Frame A hμ hcf t)
      n (coupling (transfer G 3) (transfer G 3) (transfer G t))
      (table (H := ↥(level hcf.1 e)) (G.marker e).L
        ((coord A hμ hcf e).symm.trans (frameShift A hμ hcf he).toLinearEquiv).toLinearMap
        (input G 3) (input G 3)) z a b =
      frameShift A hμ hcf he (channelKernel G e z a b) := by
  subst t
  rfl

variable [DecidableEq ι]

theorem slot_back (i : ι) (e : ℝ) (v : ι → W) (j : ι) (hj : j ≠ i) (k : ℕ) :
    input G (slotLevel i e j) (back (transfer G (slotLevel i e j)) k (slotArgs i e v j)) =
      input G 3 (back (transfer G 3) k (scalarIn A hμ hcf (v j))) := by
  rw [slotArgs,dite_eq_right hj]
  exact shifted_back G (slotLevel_other e hj).symm _ k

theorem slot_pair (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (i : ι) (e : ℝ) :
    Scheme (V := V₃ →L[ℝ] V₃ →L[ℝ] Frame A hμ hcf (slotLevel i e i))
      n (Rigidity.Profile.radial (Fin 3))
      (coupling (transfer G 3) (transfer G 3) (transfer G (slotLevel i e i)))
      (table (H := ↥(level hcf.1 e)) (G.marker e).L (slotCoord A hμ hcf i e).toLinearMap
        (input G 3) (input G 3)) :=
  shifted_pair G hq hp ht ho (slotLevel_self i e).symm

theorem slot_binary (i : ι) (e : ℝ) (z : Vector) (a b : V₃) :
    Rigidity.Profile.kernel (V := V₃ →L[ℝ] V₃ →L[ℝ] Frame A hμ hcf (slotLevel i e i))
      n (coupling (transfer G 3) (transfer G 3) (transfer G (slotLevel i e i)))
      (table (H := ↥(level hcf.1 e)) (G.marker e).L (slotCoord A hμ hcf i e).toLinearMap
        (input G 3) (input G 3)) z a b =
      frameShift A hμ hcf (slotLevel_self i e).symm (channelKernel G e z a b) :=
  shifted_kernel G (slotLevel_self i e).symm z a b

end UniqueCFT.Report.Profile
end
