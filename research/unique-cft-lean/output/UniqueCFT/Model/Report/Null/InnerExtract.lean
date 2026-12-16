module

public import UniqueCFT.Model.Report.Null.InnerDiscard

/-! The actual inner-ball expectation differs from the energy-three
profile by a family annihilated in the offset variable. The same
choice of levels suffices for all small radius exponents. -/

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
theorem inner_extract (i : ι) (X : Config ι) (hX : X ∈ (separation ι).region)
    (hxg : ∀ᶠ k in atTop, site n k (cell n k X) = X) :
    let J := innerValue hn ℓ l d (fun _ => F.pairSection) (fun _ => F.pairScale) v V i
    ∀ᶠ p : ℕ in atTop, Discard (fun s u j =>
      let k := s+u+j
      let r := s/(p+1)+u
      let y := cell n k X
      J id k r (placeGrid y) -
        innerEval (projectedFrame hμ hcf d v) i 3
          (Rigidity.Profile.kernel n (realCoupling G (innerLevel i 3))
            (realTable G ℓ l (innerLevel i 3)) X)
          (((Frame.transfer G 3).toContinuousLinearMap ^ k)
            (Frame.output G 3 (Arc.Far.interior d F.pairSection ((F.pairScale ^ k) (v i))
              V (Arc.taper hn r 0))))) := by
  intro J
  obtain ⟨m,hm⟩ := F.inner_series d G hM hC U hq hp ho hspin hg v ℓ l V hℓ i X hX
  filter_upwards [hm] with p hp'
  have ht (e : ℝ) := F.inner_mode d G v ℓ l V i e X hq hp ho hℓ hX hxg p
  exact Discard.extract (S := insert 3 (retainedLevels hμ hcf 0 m))
    (u := fun s u j => J id (s+u+j) (s/(p+1)+u) (placeGrid (cell n (s+u+j) X)))
    (v := fun s u j => F.innerFixed d G v ℓ l V i 3 X (s+u+j) (s/(p+1)+u))
    (g := fun e s u j => F.innerTerm d G v ℓ l V i e X (s+u+j) (s/(p+1)+u))
    (Finset.mem_insert_self _ _) hp' (fun e _ => (ht e).2) (Discard.small (ht 3).1)

end UniqueCFT.Report.Null.LevelFamily
end
