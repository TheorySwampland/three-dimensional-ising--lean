module

public import UniqueCFT.Model.Report.Null.InnerExtract
public import UniqueCFT.Analysis.Rigidity.Ward.InnerOffset

/-! Remove the nonscalar component at level three, and pass the
remaining interior slot to its real coordinate limit. -/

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

open Filter
open scoped Topology
open Rigidity.Profile (Config separation site_tendsto cell site le_separation_iff
  site_placeGrid base_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (ℓ : Arc.Local B P.menu.A →ₗ[B] B) (l : B →ₗ[ℝ] ℝ)
    (V : Arc.Local B P.menu.A)
    {ψ : P.menu.A → P.menu.A}
    (hℓ : StationaryLaw c w a q' (Arc.Posterior.reverse w a q' (Arc.report c D q'))
      P.menu.flip ψ ℓ)


open Rigidity.Ward (Discard)

include hM hC hq hp ho hspin hg hℓ in
theorem inner_resonant (s : ι) (X : Config ι) (hX : X ∈ (separation ι).region)
    (hxg : ∀ᶠ k in atTop, site n k (cell n k X) = X)
    (target : ℕ → Rigidity.Ward.Offset ℝ)
    (hframe : ∀ p i j : ℕ, Tendsto (fun k : ℕ =>
      let Z := Arc.Far.interior d F.pairSection ((F.pairScale^(k+i+j)) (v s)) V
        (Arc.taper hn (k/(p+1)+i) 0)
      ((Frame.transfer G 3).toContinuousLinearMap^(k+i+j)) (Frame.output G 3 Z) -
      ((Frame.transfer G 3).toContinuousLinearMap^(k+i+j))
        (scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L Z)))) atTop (𝓝 0))
    (hslot : ∀ p i j : ℕ, Tendsto (fun k : ℕ =>
      let Z := Arc.Far.interior d F.pairSection ((F.pairScale^(k+i+j)) (v s)) V
        (Arc.taper hn (k/(p+1)+i) 0)
      innerEval (projectedFrame hμ hcf d v) s 3
        (Rigidity.Profile.kernel n (realCoupling G (innerLevel s 3))
          (realTable G ℓ l (innerLevel s 3)) X)
        (((Frame.transfer G 3).toContinuousLinearMap^(k+i+j))
          (scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L Z)))) -
        target p k i j) atTop (𝓝 0)) :
    ∀ᶠ p : ℕ in atTop, Discard (fun k i j =>
      innerValue hn ℓ l d (fun _ => F.pairSection) (fun _ => F.pairScale) v V s id
        (k+i+j) (k/(p+1)+i) (placeGrid (cell n (k+i+j) X)) - target p k i j) := by
  let E := innerEval (projectedFrame hμ hcf d v) s 3
    (Rigidity.Profile.kernel n (realCoupling G (innerLevel s 3))
      (realTable G ℓ l (innerLevel s 3)) X)
  have he := F.inner_extract d G hM hC U hq hp ho hspin hg v ℓ l V hℓ s X hX hxg
  filter_upwards [he] with p hd
  let Z := fun k i j : ℕ => Arc.Far.interior d F.pairSection ((F.pairScale^(k+i+j)) (v s))
    V (Arc.taper hn (k/(p+1)+i) 0)
  refine Discard.inner
    (u := fun k i j => innerValue hn ℓ l d (fun _ => F.pairSection) (fun _ => F.pairScale)
      v V s id (k+i+j) (k/(p+1)+i) (placeGrid (cell n (k+i+j) X)))
    (v := fun k i j => E (((Frame.transfer G 3).toContinuousLinearMap^(k+i+j))
      (Frame.output G 3 (Z k i j))))
    (w := fun k i j => E (((Frame.transfer G 3).toContinuousLinearMap^(k+i+j))
      (scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L (Z k i j))))))
    (z := target p) hd ?_ (hslot p)
  intro i j
  have ht := (E.continuous.tendsto _).comp (hframe p i j)
  rw [map_zero] at ht
  exact ht.congr fun k => map_sub E _ _

end UniqueCFT.Report.Null.LevelFamily
end
