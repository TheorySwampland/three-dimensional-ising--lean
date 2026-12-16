module

public import UniqueCFT.Model.Report.Profile.Shift
public import UniqueCFT.Lattice.Report.Profile.Result

/-! The magnetic fixed point supplies both resampling differences and
the posterior used for discrete dilation. This gives the bilinear
profile on the actual lifted local ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open Rigidity.Profile
open scoped Classical TensorProduct

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {H : Type} [AddCommGroup H] [Module ℝ H]
    {L : Arc.Local A P.menu.A →ₗ[A] Arc.Mark A H}
    {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {X : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {π : Arc.Mark A H →ₗ[ℝ] Z}
    {J : V →ₗ[ℝ] Arc.Local A P.menu.A} {U : W →ₗ[ℝ] Arc.Local A P.menu.A}

theorem critical_table_scheme (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hl : let _ := localTopology P.menu.A; ScalarRead L)
    (hz : ∀ Y ∈ Resampling.extended B w a q, L Y = 0)
    (hF : ∀ Y, π (L (Arc.Posterior.reverse w a q T Y)) = F (π (L Y)))
    (hJ : ∀ v, Arc.Posterior.reverse w a q T (J v) - J (X v) ∈ Resampling.extended B w a q)
    (hU : ∀ u, Arc.Posterior.reverse w a q T (U u) - U (E u) ∈ Resampling.extended B w a q) :
    Scheme (V := V →L[ℝ] W →L[ℝ] Z) n (Rigidity.Profile.radial (Fin 3))
      (coupling X E F) (table L π J U) :=
  table_scheme (critical_solved hq hc ht ho hs hk hf) hc ho hn hl hz
    (family_shift G hq hc) hF hJ hU

end UniqueCFT.Report.Profile
end
