module

public import UniqueCFT.Model.Report.Null.InteriorLevels
public import UniqueCFT.Model.Report.Null.FamilyOrder
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorLimit
public import UniqueCFT.Lattice.Report.Null.StationaryLaw

/-! In a stationary family, one finite sum of actual levels suffices
for the whole interior contribution at a fixed insertion site. All
offsets of the inner and outer powers share the same finite cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Filter
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open Arc (Mark Differential taper prod)
open Arc.Far
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct Topology

variable {A B H : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] {ι : Type*} [Fintype ι] {n : ℕ}

def innerValue {Y : Type} (hn : 2 ≤ n) (ℓ : Arc.Local B Y →ₗ[B] B)
    (l : B →ₗ[ℝ] ℝ) (D : Differential A B)
    (M : ι → Mark A H →ₗ[A] Arc.Local A Y) (T : ι → Module.End ℝ (Mark A H))
    (v : ι → Mark A H) (V : Arc.Local B Y) (i : ι)
    (R : Arc.Local B Y → Arc.Local B Y) (k r : ℕ) (y : ι → Site) :=
  let u := fun t => ((T t)^k) (v t)
  let F := legs (fun t => D.lowerMap (M t)) (fun t => D.project.toLinearMap.rTensor _ (u t)) y
  let W := interior D (M i) (u i) V (taper hn r 0)
  l (ℓ (prod B Y (shiftA B Y (y i) (R W)) (omitAt F i)))

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ H]
    {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {w : Weight} {a : P.menu.A} {S : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P S.slot μ n S.positive Δ K}
    {hs : Sound S μ Δ good} {hk : Eligible P S.slot μ K}
    {hf : Lift.step S μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {B₀ : Base B} {q : B ⊗[ℝ] Space P.menu.A} {ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local B P.menu.A →ₗ[B] B} {W : Arc.Reading B₀ n P.menu.A}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem LevelFamily.interior_series
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B₀ q W)
    (hq : Resampling.realPart B₀ q = encoded P μ K w a) (hc : Resampling.RegularEnergy w a q)
    (hℓ : StationaryLaw B₀ w a q (Arc.Posterior.reverse w a q W) P.menu.flip ψ ℓ)
    (l : B →ₗ[ℝ] ℝ) (D : Differential A B)
    (M : ι → Mark A H →ₗ[A] Arc.Local A P.menu.A) (T : ι → Module.End ℝ (Mark A H))
    (v : ι → Mark A H) (V : Arc.Local B P.menu.A) (i : ι)
    (y : ℕ → ι → Site) (C : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ᶠ k in atTop, ∀ t, (latticeRadius (y k t):ℝ) ≤ C * (n:ℝ)^k)
    (hd : ∀ᶠ k in atTop, ∀ t, t ≠ i → δ * (n:ℝ)^k ≤ (latticeRadius (y k t-y k i):ℝ)) :
    let J := innerValue hn ℓ l D M T v V i
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ u j : ℕ,
      Tendsto (fun k : ℕ =>
        J id (k+u+j) (k/(m+1)+u) (y (k+u+j)) -
        ∑ e ∈ insert 3 (retainedLevels hμ hcf 0 d),
          J (fun Z => (F.marker e).M ((F.marker e).L Z))
            (k+u+j) (k/(m+1)+u) (y (k+u+j))) atTop (𝓝 0) := by
  intro J
  exact interior_position_limit hn hδ (J id)
    (fun d k r x => ∑ e ∈ insert 3 (retainedLevels hμ hcf 0 d),
      J (fun Z => (F.marker e).M ((F.marker e).L Z)) k r x)
    (fun k x => ∀ t, (latticeRadius (x t):ℝ) ≤ C * (n:ℝ)^k)
    (fun k x => ∀ t, t ≠ i → δ * (n:ℝ)^k ≤ (latticeRadius (x t-x i):ℝ))
    (interior_levels hμ hcf h hL hr (fun e => (F.marker e).L) (fun e => (F.marker e).M)
      hq (fun e => (F.marker e).Lbase) F.continuous F.annihilates (fun e => (F.marker e).LM)
      F.orthogonal hℓ.continuous hℓ.kill hc l D M T v V hn i C hδ)
    y hy hd

end UniqueCFT.Report.Null
end
