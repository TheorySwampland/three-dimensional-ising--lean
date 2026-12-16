module

public import UniqueCFT.Model.Report.Null.ShiftFinite
public import UniqueCFT.Model.Report.Null.FamilyOrder

/-! Every requested order of decay can be attained by a translation
difference in the actual deformed posterior. The auxiliary spherical
readouts are constructed at all levels from the center law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}

theorem family_shift (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (d s : ℕ) (i : Site) :
    ∃ N : ℕ, ∀ V : Arc.Local A P.menu.A,
      Arc.Far.FiniteOrder d s (fun k => Resampling.project B w a q k
        (((shiftA A P.menu.A i - 1)^N) V)) :=
  shift_finite hμ hcf h hL hr hq hc (fun e => (F.marker e).L)
    (fun e => (F.marker e).Lbase) F.continuous F.annihilates d s i

omit [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A] [MeasurableSpace P.menu.A]
  [MeasurableSingletonClass P.menu.A] in
theorem critical_solved (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K) : Arc.Posterior.Solved w a q T := by
  have hi : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  exact Arc.Posterior.solved D hi ht hc.compatible ho

theorem critical_shift (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 2 ≤ n)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hu : Arc.Posterior.CenterLaw w a q q T)
    (d s : ℕ) (i : Site) :
    ∃ N : ℕ, ∀ V : Arc.Local A P.menu.A,
      Arc.Far.FiniteOrder d s (fun k => Resampling.project B w a q k
        (((shiftA A P.menu.A i - 1)^N) V)) := by
  obtain ⟨F⟩ := level_family hμ hcf h hs hk hf hL hr hn hq hc ht ho hu
  exact family_shift F hq hc d s i

end UniqueCFT.Report.Profile
end
