module

public import UniqueCFT.Model.Report.Profile.OuterFrame
public import UniqueCFT.Model.Report.Null.HighDecay
public import UniqueCFT.Lattice.Report.Profile.ManyRemote
import Mathlib.Tactic.NormNum

/-! The general radial channel, with all multiplicities allowed at
the terminal point, has an integrable tail for every energy at least
three. The estimate holds in the full multilinear operator norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Filter Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level)
open Rigidity.Profile
open Arc (Mark Position meanToMark markToMean)
open Arc.Far
open scoped Classical TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {V : Arc.Local A P.menu.A}
    {T : Arc.Reading B n P.menu.A}
    {τ : Type*} [Fintype τ]

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

variable [DecidableEq τ] [Nontrivial τ] {e D₀ : ℝ} {S : Set (Config τ)}
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)
    (l : A →ₗ[ℝ] ℝ)

include hq hc ht ho hℓ

theorem outer_bound_above (hD : 0 < D₀) (he : D₀ ≤ e)
    (hS : IsCompact S) (hδ : S ⊆ (separation τ).region) :
    ∃ c R M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ x ∈ S, ∀ z : Rigidity.Profile.Vector, R < ‖z‖ →
      ‖Rigidity.Profile.kernel n (realCoupling G (outerLevel e))
        (realTable G ℓ l (outerLevel e)) (extend x z)‖ ≤ M / ‖z‖^(D₀+c) := by
  let d := outerLevel (ι := τ) e
  have hT := critical_solved hq hc ht ho hs hk hf
  refine many_remote (V := fun i => Frame A hμ hcf (d i))
    (f := realTable G ℓ l d) (ℓ := ℓ) hℓ.meanContinuous l
    (fun i => Frame.input G (d i)) (realTable_apply G ℓ l d) ?_
    (critical_real G hq hc ht ho hℓ l d) hD hS hδ
  intro v X u
  exact G.marked_decay hq hc ho hℓ hT hD.le he (hD.trans_le he)
    (Frame.coord A hμ hcf e v) X u

theorem outer_bound (he : 3 ≤ e) (hS : IsCompact S) (hδ : S ⊆ (separation τ).region) :
    ∃ c R M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ x ∈ S, ∀ z : Rigidity.Profile.Vector, R < ‖z‖ →
      ‖Rigidity.Profile.kernel n (realCoupling G (outerLevel e))
        (realTable G ℓ l (outerLevel e)) (extend x z)‖ ≤ M / ‖z‖^(3+c) :=
  outer_bound_above G hq hc ht ho hℓ l (by norm_num) he hS hδ

end UniqueCFT.Report.Profile
end
