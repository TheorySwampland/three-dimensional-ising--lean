module

public import UniqueCFT.Model.Report.Profile.Frame
public import UniqueCFT.Lattice.Report.Profile.Channel

/-! Lifted input, output and transfer on the common real normed
coordinates of a magnetic level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile.Frame

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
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

open _root_.UniqueCFT.Radial (level finite_level)

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T) (d : ℝ)

def input : Frame A hμ hcf d →ₗ[ℝ] Arc.Local A P.menu.A :=
  ((G.marker d).M.restrictScalars ℝ).comp (coord A hμ hcf d).toLinearMap

def output : Arc.Local A P.menu.A →ₗ[ℝ] Frame A hμ hcf d :=
  (coord A hμ hcf d).symm.toLinearMap.comp ((G.marker d).L.restrictScalars ℝ)

theorem input_apply (x : Frame A hμ hcf d) :
    input G d x = (G.marker d).M (coord A hμ hcf d x) := rfl

theorem output_apply (x : Arc.Local A P.menu.A) :
    output G d x = (coord A hμ hcf d).symm ((G.marker d).L x) := rfl

@[simp] theorem output_input (x : Frame A hμ hcf d) : output G d (input G d x) = x := by
  rw [output_apply,input_apply,(G.marker d).LM,LinearEquiv.symm_apply_apply]

theorem transfer_exists :
    ∃ E : Frame A hμ hcf d ≃L[ℝ] Frame A hμ hcf d,
      (∀ x, coord A hμ hcf d (E x) = (G.marker d).C (coord A hμ hcf d x)) ∧
      PowerEstimate n B.order d E :=
  critical_level_power G d

def transfer : Frame A hμ hcf d ≃L[ℝ] Frame A hμ hcf d :=
  (transfer_exists G d).choose

theorem transfer_apply (x : Frame A hμ hcf d) :
    coord A hμ hcf d (transfer G d x) = (G.marker d).C (coord A hμ hcf d x) :=
  (transfer_exists G d).choose_spec.1 x

theorem power : PowerEstimate n B.order d (transfer G d) :=
  (transfer_exists G d).choose_spec.2

theorem nilpotent :
    ((transfer G d).toContinuousLinearMap - Real.exp (-Real.log n*d) • 1)^B.order = 0 := by
  have he : B.Small 1 ((G.marker d).C -
      algebraMap ℝ A (realMode hμ hcf h hs hk hf hL hr hn d).value • LinearMap.id) :=
    (G.marker d).Cbase
  rw [realMode_value] at he
  let Z : Frame A hμ hcf d →ₗ[A] Frame A hμ hcf d := (G.marker d).C
  let _ : IsScalarTower ℝ A (Frame A hμ hcf d) :=
    inferInstanceAs (IsScalarTower ℝ A (A ⊗[ℝ] ↥(level hcf.1 d)))
  exact marker_power_zero (B := B) (V := Frame A hμ hcf d) (T := transfer G d)
    (C := Z) (transfer_apply G d) he

theorem left (x : Arc.Local A P.menu.A) :
    output G d (Arc.Posterior.reverse w a q T x) = transfer G d (output G d x) := by
  apply (coord A hμ hcf d).injective
  rw [transfer_apply,output_apply,output_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply,critical_left]

theorem right (x : Frame A hμ hcf d) :
    Arc.Posterior.reverse w a q T (input G d x) - input G d (transfer G d x) ∈
      Resampling.extended B w a q := by
  rw [input_apply,input_apply,transfer_apply]
  exact critical_right G d _

end UniqueCFT.Report.Profile.Frame
end
