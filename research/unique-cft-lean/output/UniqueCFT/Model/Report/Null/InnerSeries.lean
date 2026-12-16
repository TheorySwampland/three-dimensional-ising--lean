module

public import UniqueCFT.Model.Report.Null.InnerSample
public import UniqueCFT.Lattice.Report.Arc.Far.SampleExterior
public import UniqueCFT.Analysis.Rigidity.Profile.Linear

/-! A separated continuum configuration supplies simultaneous size
and gap bounds at all sufficiently fine grids. Consequently the same
finite set of radial levels works for all the interior offsets. -/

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

private theorem grid_separation (hn : 2 ≤ n) (i : ι) (X : Config ι)
    (hX : X ∈ (separation ι).region) :
    let y := fun k => placeGrid (cell n k X)
    ∃ C δ : ℝ, 0 < δ ∧
      (∀ᶠ k in atTop, ∀ t, (latticeRadius (y k t):ℝ) ≤ C * (n:ℝ)^k) ∧
      (∀ᶠ k in atTop, ∀ t, t ≠ i → δ * (n:ℝ)^k ≤ (latticeRadius (y k t-y k i):ℝ)) := by
  intro y
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < (separation ι).val X from hX)
  have hx := site_tendsto hn X
  refine ⟨‖X‖+1,δ,hδ,?_,?_⟩
  · filter_upwards [hx.norm.eventually (gt_mem_nhds (lt_add_one ‖X‖))] with k hk
    intro t
    have hu : ‖site n k (cell n k X)‖ ≤ (‖X‖+1)*((n:ℝ)^k)^0 := by
      rw [pow_zero,mul_one]
      exact le_of_lt hk
    simpa only [zero_add,pow_one] using Sample.marked_size hn hu t
  · have hs := ((separation ι).continuous.tendsto _).comp hx
    filter_upwards [hs.eventually (lt_mem_nhds hδ')] with k hk
    intro t ht
    change δ * (n:ℝ)^k ≤ (latticeRadius
      (placeGrid (cell n k X) t - placeGrid (cell n k X) i) : ℝ)
    rw [Sample.lattice_distance hn k,site_placeGrid,mul_comm δ]
    exact mul_le_mul_of_nonneg_left
      ((le_separation_iff (x := site n k (cell n k X))).mp (le_of_lt hk) i t (Ne.symm ht))
      (pow_pos (base_pos hn) _).le

include hM hC hq hp ho hspin hg hℓ in
theorem inner_series (i : ι) (X : Config ι) (hX : X ∈ (separation ι).region) :
    let J := innerValue hn ℓ l d (fun _ => F.pairSection) (fun _ => F.pairScale) v V i
    ∃ m : ℕ, ∀ᶠ p : ℕ in atTop, ∀ u j : ℕ,
      Tendsto (fun s : ℕ =>
        let k := s+u+j
        let r := s/(p+1)+u
        let y := cell n k X
        J id k r (placeGrid y) -
        ∑ e ∈ insert 3 (retainedLevels hμ hcf 0 m),
          innerEval (projectedFrame hμ hcf d v) i e
            (Rigidity.Profile.normalized (realCoupling G (innerLevel i e))
              (realTable G ℓ l (innerLevel i e)) k y)
            (((Frame.transfer G e).toContinuousLinearMap ^ k)
              (Frame.output G e (Arc.Far.interior d F.pairSection ((F.pairScale ^ k) (v i))
                V (Arc.taper hn r 0))))) atTop (𝓝 0) := by
  intro J
  obtain ⟨C,δ,hδ,hy,hd⟩ := grid_separation hn i X hX
  obtain ⟨m,hm⟩ := G.interior_series hq hp hℓ l d (fun _ => F.pairSection)
    (fun _ => F.pairScale) v V i (fun k => placeGrid (cell n k X)) C hδ hy hd
  refine ⟨m,hm.mono fun p hp' u j => (hp' u j).congr fun s => ?_⟩
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun e _ => ?_)
  exact F.inner_sample d G hM hC U hq hp ho hspin hg v ℓ l V i e _ _ _

end UniqueCFT.Report.Null.LevelFamily
end
