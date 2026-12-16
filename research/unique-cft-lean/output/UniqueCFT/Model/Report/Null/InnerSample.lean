module

public import UniqueCFT.Model.Report.Null.InnerLegs
public import UniqueCFT.Model.Report.Profile.InnerFrame

/-! An interior contribution projected to a single physical level,
expressed as a free slot of the original many-point table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
open Spatial
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {c : Base B}
    {q' : B ⊗[ℝ] Space P.menu.A}
    (d : Arc.Differential A B) (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q' (Arc.report c D q'))

open Arc.Far Profile
open Rigidity.Profile (Grid placeGrid)

variable {ι : Type*}
    (hM : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (hC : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C)
    (U : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart c q' = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q') (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q')
    (hg : ∀ g, (Cube.action.relabel U.act g).SymmetricRing w q')
    (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf))

variable [Fintype ι] [DecidableEq ι]
    (ℓ : Arc.Local B P.menu.A →ₗ[B] B) (l : B →ₗ[ℝ] ℝ)
    (V : Arc.Local B P.menu.A)

include hM hC hq hp ho hspin hg in
theorem inner_sample (i : ι) (e : ℝ) (k r : ℕ) (y : Grid (ι × Fin 3)) :
    innerValue hn ℓ l d (fun _ => F.pairSection) (fun _ => F.pairScale) v V i
      (fun Z => (G.marker e).M ((G.marker e).L Z)) k r (placeGrid y) =
    innerEval (projectedFrame hμ hcf d v) i e
      (Rigidity.Profile.normalized (realCoupling G (innerLevel i e)) (realTable G ℓ l (innerLevel i e)) k y)
      (((Frame.transfer G e).toContinuousLinearMap ^ k)
        (Frame.output G e (Arc.Far.interior d F.pairSection ((F.pairScale ^ k) (v i))
          V (Arc.taper hn r 0)))) := by
  rw [inner_normalized]
  unfold innerValue
  dsimp only
  rw [F.inner_legs d G hM hC U hq hp ho hspin hg v k]

end UniqueCFT.Report.Null.LevelFamily
end
