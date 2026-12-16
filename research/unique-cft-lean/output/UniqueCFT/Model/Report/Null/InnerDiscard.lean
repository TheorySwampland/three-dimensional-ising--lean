module

public import UniqueCFT.Model.Report.Null.InnerSeries
public import UniqueCFT.Model.Report.Null.PairLeg
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorMode
import Mathlib.Tactic.Ring

/-! Each growing interior marker can be evaluated on the limiting
kernel on a fixed grid. The nonresonant markers satisfy the finite
recurrence in the offset variable. -/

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

open Rigidity.Profile (Config site cell separation normalized)
open Rigidity.Arc (inducedGroup inducedSpace)
open Rigidity.Ward (Discard slot_error slot_discard legValue)
open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (ℓ : Arc.Local B P.menu.A →ₗ[B] B) (l : B →ₗ[ℝ] ℝ)
    (V : Arc.Local B P.menu.A) (i : ι) (e : ℝ) (X : Config ι)

def innerCoeff (k r : ℕ) : Frame B hμ hcf e :=
  ((Frame.transfer G e).toContinuousLinearMap ^ k)
    (Frame.output G e (Arc.Far.interior d F.pairSection ((F.pairScale ^ k) (v i))
      V (Arc.taper hn r 0)))

def innerTerm (k r : ℕ) : ℝ :=
  innerEval (projectedFrame hμ hcf d v) i e
    (Rigidity.Profile.normalized (realCoupling G (innerLevel i e))
      (realTable G ℓ l (innerLevel i e)) k (cell n k X))
    (F.innerCoeff d G v V i e k r)

def innerFixed (k r : ℕ) : ℝ :=
  innerEval (projectedFrame hμ hcf d v) i e
    (Rigidity.Profile.kernel n (realCoupling G (innerLevel i e))
      (realTable G ℓ l (innerLevel i e)) X)
    (F.innerCoeff d G v V i e k r)

variable [Nontrivial ι] {ψ : P.menu.A → P.menu.A}
    (hq : Resampling.realPart c q' = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q') (ho : Odd n)
    (hℓ : StationaryLaw c w a q' (Arc.Posterior.reverse w a q' (Arc.report c D q'))
      P.menu.flip ψ ℓ)
    (hX : X ∈ (separation ι).region)
    (hxg : ∀ᶠ k in atTop, site n k (cell n k X) = X)

include hq hp ho hℓ hX hxg in
theorem inner_mode (m : ℕ) :
    (∀ u j : ℕ, Tendsto (fun s : ℕ =>
      F.innerTerm d G v ℓ l V i e X (s+u+j) (s/(m+1)+u) -
        F.innerFixed d G v ℓ l V i e X (s+u+j) (s/(m+1)+u)) atTop (𝓝 0)) ∧
    (e ≠ 3 → Discard (fun s u j =>
      F.innerTerm d G v ℓ l V i e X (s+u+j) (s/(m+1)+u))) := by
  let _ := inducedGroup (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
  let _ := inducedSpace (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
  let C := (Frame.transfer G e).toContinuousLinearMap
  let T₀ := LinearMap.toContinuousLinearMap F.pairScale
  let J := interiorSlot (H := ↥(level hcf.1 e)) (Z := Frame B hμ hcf e) d F.pairSection V (G.marker e).L LinearMap.id
    (Frame.coord B hμ hcf e).symm.toLinearMap hn
  have hJ := interiorSlot_bound (H := ↥(level hcf.1 e)) (Z := Frame B hμ hcf e) d F.pairSection V (G.marker e).L LinearMap.id
    (Frame.coord B hμ hcf e).symm.toLinearMap hn (G.continuous e)
  have ht := critical_real G hq hp (Arc.report_matches c D q') ho hℓ l (innerLevel i e)
  have hleg (k r : ℕ) : legValue C T₀ J (v i) k r = F.innerCoeff d G v V i e k r := by
    unfold legValue J T₀
    rw [interiorSlot_apply,Arc.Far.power_apply]
    rfl
  let W := innerEval (projectedFrame hμ hcf d v) i e
  constructor
  · intro u j
    have hw := slot_error (y := fun k => cell n k X) ht hX hxg W C T₀ J (v i) hJ m u j
    simpa only [hleg] using! hw
  intro he
  have hC : (C - Real.exp (-e * Real.log n) • 1)^c.order = 0 := by
    rw [show -e * Real.log n = -Real.log n * e by ring]
    exact Frame.nilpotent G e
  have hT : (T₀ - Real.exp (3 * Real.log n) • 1)^b.order = 0 :=
    scale_nilpotent F.pairTransfer F.pairTransfer_small
  have hw := slot_discard (y := fun k => cell n k X) ht hX hxg W C T₀ J (v i) hJ he hC hT m
  simpa only [hleg] using! hw

end UniqueCFT.Report.Null.LevelFamily
end
