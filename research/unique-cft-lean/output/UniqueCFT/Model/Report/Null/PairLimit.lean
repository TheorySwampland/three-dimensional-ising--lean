module

public import UniqueCFT.Model.Report.Null.PairFamily
public import UniqueCFT.Model.Report.Null.FamilyLaw
public import UniqueCFT.Model.Report.Profile.Shift
public import UniqueCFT.Lattice.Report.Profile.Pairing

/-! Existence of the pairing on a physical family of levels. The
stationary mean, the high-order shift bounds and the inverse marking
are all taken over the same finite coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Spatial
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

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
    {q : A ⊗[ℝ] Space P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart b q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)


include hq hp ho hspin hg

theorem pair_limit {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (G.act Cube.negative) ℓ) :
    ∃ H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A, Profile.PairLimit ℓ F.pairSection F.pairTransfer n
      Profile.unitPoint H := by
  have S := Profile.critical_solved hq hp (Arc.report_matches b D q) ho hs hk hf
  exact Profile.pair_limit S hp ho hn hℓ (Profile.family_shift F hq hp)
    (F.pair_motion G ho hp hspin hg S) _ Profile.unitPoint_ne

theorem stationary_pair :
    ∃ (ℓ : Arc.Local A P.menu.A →ₗ[A] A) (H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A),
      StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
        P.menu.flip (G.act Cube.negative) ℓ ∧
      Profile.PairLimit ℓ F.pairSection F.pairTransfer n Profile.unitPoint H := by
  obtain ⟨ℓ,hℓ⟩ := F.stationary hq hp ho G hspin (hg Cube.negative)
  obtain ⟨H,hH⟩ := F.pair_limit G hq hp ho hspin hg hℓ
  exact ⟨ℓ,H,hℓ,hH⟩

end UniqueCFT.Report.Null.LevelFamily
end
