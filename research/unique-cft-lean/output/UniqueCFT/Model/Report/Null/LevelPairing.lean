module

public import UniqueCFT.Model.Report.Null.JetLevel
public import UniqueCFT.Analysis.Rigidity.Arc.RealForm

/-! The degree-three step on the physical scalar space and the
two-point form to be tested along each finite complex arc. The same
level family fixes both the step and the normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open _root_.UniqueCFT.Rigidity.Arc (RealJet)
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
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)

def scalarStep : Module.End A (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :=
  (n:A)^3 • ((levelProject hμ hcf A 3).comp
    ((F.marker 3).C.comp (levelInclude hμ hcf A 3)))

theorem scalarStep_apply (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    F.scalarStep v =
      (n:A)^3 • levelProject hμ hcf A 3 ((F.marker 3).C (levelInclude hμ hcf A 3 v)) := rfl

def Pairing : Prop :=
  ∃ H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A,
    (∀ u v, b.residue (H u v) =
      ⟪coefficient b.residue.toLinearMap u,coefficient b.residue.toLinearMap v⟫) ∧
    ∀ t ≤ b.order-1, ∀ ψ : A →ₐ[ℝ] RealJet t, ∀ u v,
      ψ (H u v) = ψ (H v u) ∧ ψ (H (F.scalarStep u) v) = ψ (H u (F.scalarStep v))

end UniqueCFT.Report.Null.LevelFamily
end
