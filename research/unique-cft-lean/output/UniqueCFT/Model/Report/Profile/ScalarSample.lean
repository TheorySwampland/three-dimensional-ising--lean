module

public import UniqueCFT.Model.Report.Profile.ScalarKernel
public import UniqueCFT.Model.Report.Null.PairProjection
public import UniqueCFT.Lattice.Report.Arc.ConnectionSum
public import UniqueCFT.Lattice.Report.Profile.Calibration

/-! The scalar lattice samples use the same section and projection as
the operator connection after lowering its coefficient ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete inducedOperator)
open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (output)
open scoped Classical TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {b : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    {c : Base B} {q' : B ⊗[ℝ] Space P.menu.A} {T' : Arc.Reading c n P.menu.A}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q' T')

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)

def scalarSample (V : Arc.Local B P.menu.A) (z : Site) :
    let _ := inducedGroup W
    let _ := inducedSpace W
    W →L[ℝ] W := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  let L := (levelProject hμ hcf B 3).comp (G.marker 3).L
  exact Arc.pairOperator (LinearEquiv.refl ℝ W) L V G.pairSection z

theorem scalarSample_apply (V : Arc.Local B P.menu.A) (z : Site) (x : W) :
    scalarSample G V z x = scalarOut B hμ hcf (output G 3
      (Arc.prod B P.menu.A (Frame.input G 3 (scalarIn B hμ hcf x))
        (shiftA B P.menu.A z V))) := rfl

theorem calibration_of_sample (hq : Resampling.realPart c q' = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q') (ht : T'.Matches D q') (ho : Odd n)
    (δ : Arc.Differential A B)
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    (V : Arc.Local B P.menu.A)
    (hM : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M) :
    let _ := inducedGroup W
    let _ := inducedSpace W
    let _ := inducedComplete W
    let L := (levelProject hμ hcf B 3).comp (G.marker 3).L
    let Q := fun j => Arc.connection δ L F.pairSection V (Arc.taper hn j 0)
    let Qr := fun j => inducedOperator (E := W) (F := W) ((Q j).restrictScalars ℝ)
    (∃ d > (0:ℝ), ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Site, 1 < ‖realPoint z‖ →
      ‖scalarSample G V z - scalarKernel G V (realPoint z)‖ ≤ M/‖realPoint z‖^(3+d)) →
    ∃ Γ : W →L[ℝ] W, ∃ d M N : ℝ, 0 < d ∧ 0 ≤ M ∧ 0 ≤ N ∧ ∀ j : ℕ, 1 ≤ j →
      ‖Qr j - Rigidity.Ward.annulus radialCut (scalarKernel G V) (j*Real.log n) - Γ‖ ≤
        M/(Real.exp (j*Real.log n))^d + N*(Real.exp (j*Real.log n))^(-1/2:ℝ) := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  let _ := inducedComplete W
  let L := (levelProject hμ hcf B 3).comp (G.marker 3).L
  let Q := fun j => Arc.connection δ L F.pairSection V (Arc.taper hn j 0)
  let Qr := fun j => inducedOperator (E := W) (F := W) ((Q j).restrictScalars ℝ)
  let e := LinearEquiv.refl ℝ W
  let Z := Arc.coordinateMark e (L.comp (δ.dotMap F.pairSection))
  have hm : δ.lowerMap F.pairSection = G.pairSection := by
    have he := PairMarker.lower_J hμ hcf h hs hk hf hL hr hn (F.marker 3) δ
    rw [hM] at he
    exact he
  have hp := Arc.connection_sum e δ L F.pairSection V hn
  rw [hm] at hp
  exact calibrated_pair (critical_pair G hq hc ht ho 3 3 3) (Frame.power G 3)
    (scalarSample G V) (scalarIn B hμ hcf) (scalarOut B hμ hcf) (output G 3 V) Z Qr hp

end UniqueCFT.Report.Profile
end
