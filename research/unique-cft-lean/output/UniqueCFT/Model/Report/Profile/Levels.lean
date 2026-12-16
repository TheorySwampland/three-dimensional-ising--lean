module

public import UniqueCFT.Model.Report.Profile.FrameTransfer
public import UniqueCFT.Model.Report.Profile.ManyResult
public import UniqueCFT.Model.Report.Profile.Result

/-! The radial and configuration profiles use the same normalized
marking and transfer at every energy, including multiplicities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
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

open _root_.UniqueCFT.Radial (level finite_level)

open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (input output coord transfer)

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

def levelPair (d e f : ℝ) (z : Site) :
    Frame A hμ hcf d →L[ℝ] Frame A hμ hcf e →L[ℝ] Frame A hμ hcf f :=
  table (H := ↥(level hcf.1 f)) (G.marker f).L (coord A hμ hcf f).symm.toLinearMap
    (input G d) (input G e) z

theorem levelPair_apply (d e f : ℝ) (z : Site)
    (x : Frame A hμ hcf d) (y : Frame A hμ hcf e) :
    levelPair G d e f z x y = output G f
      (Arc.prod A P.menu.A (input G d x) (shiftA A P.menu.A z (input G e y))) := rfl

variable {ι : Type*} [Fintype ι]

def levelMany (d : ι → ℝ) (e : ℝ) (z : Grid (ι × Fin 3)) :
    ContinuousMultilinearMap ℝ (fun i => Frame A hμ hcf (d i)) (Frame A hμ hcf e) :=
  many (H := ↥(level hcf.1 e)) (V := fun i => Frame A hμ hcf (d i))
    (G.marker e).L (coord A hμ hcf e).symm.toLinearMap (fun i => input G (d i)) z

theorem levelMany_apply (d : ι → ℝ) (e : ℝ) (z : Grid (ι × Fin 3))
    (v : ∀ i, Frame A hμ hcf (d i)) :
    levelMany G d e z v = output G e
      (Arc.Far.bundle (fun i => shiftA A P.menu.A (placeGrid z i) (input G (d i) (v i)))) := rfl

variable (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
include hq hc ht ho

theorem critical_pair (d e f : ℝ) :
    Scheme (V := Frame A hμ hcf d →L[ℝ] Frame A hμ hcf e →L[ℝ] Frame A hμ hcf f)
      n (Rigidity.Profile.radial (Fin 3)) (coupling (transfer G d) (transfer G e) (transfer G f))
      (levelPair G d e f) := by
  unfold levelPair
  exact critical_table_scheme (A := A) (P := P) (V := Frame A hμ hcf d)
    (W := Frame A hμ hcf e) (Z := Frame A hμ hcf f)
    (H := ↥(level hcf.1 f)) (L := (G.marker f).L)
    (π := (coord A hμ hcf f).symm.toLinearMap) (J := input G d) (U := input G e)
    (X := transfer G d) (E := transfer G e) (F := transfer G f) G hq hc ht ho
    (G.continuous f) (G.annihilates f) (Frame.left G f) (Frame.right G d) (Frame.right G e)

theorem critical_levels [DecidableEq ι] [Nontrivial ι] (d : ι → ℝ) (e : ℝ) :
    Scheme (V := ContinuousMultilinearMap ℝ (fun i => Frame A hμ hcf (d i)) (Frame A hμ hcf e))
      n (separation ι) (manyCoupling (V := fun i => Frame A hμ hcf (d i))
        (fun i => transfer G (d i)) (transfer G e)) (levelMany G d e) := by
  unfold levelMany
  exact critical_many_scheme (A := A) (P := P) (Z := Frame A hμ hcf e)
    (H := ↥(level hcf.1 e)) (L := (G.marker e).L)
    (V := fun i => Frame A hμ hcf (d i)) (π := (coord A hμ hcf e).symm.toLinearMap)
    (J := fun i => input G (d i)) (X := fun i => transfer G (d i)) (F := transfer G e)
    G hq hc ht ho (G.continuous e) (G.annihilates e) (Frame.left G e)
    (fun i => Frame.right G (d i))

end UniqueCFT.Report.Profile
end
