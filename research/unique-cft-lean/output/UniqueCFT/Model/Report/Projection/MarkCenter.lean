module

public import UniqueCFT.Model.Report.Projection.Center
public import UniqueCFT.Model.Report.JetMark
public import UniqueCFT.Model.Report.Null.LevelFixed
public import UniqueCFT.Model.Report.Null.RealMode
public import UniqueCFT.Lattice.Report.Null.Layer
public import UniqueCFT.Lattice.Report.Null.Scalar

/-! The residue of the actual projected marking is the real central
reading. This uses only the first augmentation layer of the marker. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Null Lift
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space BlockMap JetChart)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {A : Type} [CommRing A] [Algebra ℝ A] {b : Base A}

theorem coefficient_of_small {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {t : X →ₗ[ℝ] Y} {T : A ⊗[ℝ] X →ₗ[A] A ⊗[ℝ] Y}
    (ht : b.Small 1 (T - t.baseChange A)) (x : A ⊗[ℝ] X) :
    coefficient b.residue.toLinearMap (T x) = t (coefficient b.residue.toLinearMap x) := by
  have ha : b.annihilates 1 b.residue.toLinearMap := by
    intro a h
    rw [pow_one] at h
    exact h
  have he := Base.coefficient_zero (ht x) ha
  rwa [LinearMap.sub_apply,map_sub,coefficient_baseChange,sub_eq_zero] at he

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {B : BlockMap P n w a D.slot D.parameter} {q₀ : Space P.menu.A} (M : JetChart D B q₀)
    (hL : Local K R) (hr : R < 1/2)

theorem coefficient_marked {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (k : ↥(localized P.menu.A) →ₗ[ℝ] X) (s : X →ₗ[ℝ] Y)
    {L : Arc.Local A P.menu.A →ₗ[A] A ⊗[ℝ] X}
    (hl : b.Small 1 (L - k.baseChange A)) (v : A ⊗[ℝ] M.E) :
    coefficient b.residue.toLinearMap (M.markChart ((s.baseChange A).comp L) v) =
      s (k (Arc.root w a (M.J (coefficient b.residue.toLinearMap v)))) := by
  change coefficient b.residue.toLinearMap (s.baseChange A
    (L ((Arc.root w a).baseChange A (M.J.toLinearMap.baseChange A v)))) = _
  rw [coefficient_baseChange,coefficient_of_small hl,coefficient_baseChange,
    coefficient_baseChange,ContinuousLinearMap.coe_coe]

theorem mark_center_of_small {L : Arc.Local A P.menu.A →ₗ[A] A ⊗[ℝ] ↥(level hcf.1 3)}
    (hl : b.Small 1 (L - (radialRead hμ hcf hL hr a 3).baseChange A))
    (v : A ⊗[ℝ] M.E) :
    coefficient b.residue.toLinearMap (M.markChart ((levelProject hμ hcf A 3).comp L) v) =
      center hμ hcf hL hr w a (M.J (coefficient b.residue.toLinearMap v)) := by
  have he := coefficient_marked (A := A) (b := b) (L := L)
    (X := ↥(level hcf.1 3)) (Y := ↥(_root_.UniqueCFT.Radial.scalarLevel hμ hcf))
    M (radialRead hμ hcf hL hr a 3)
    (_root_.UniqueCFT.Radial.symmetricProjection hμ hcf 3).toLinearMap hl v
  rw [center_apply]
  unfold levelProject
  exact he

variable [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K) (hn : 1 < n)
    {Q : System b ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A)}

theorem mark_center (m : Marker Q) (v : A ⊗[ℝ] M.E) :
    coefficient b.residue.toLinearMap (M.markChart ((levelProject hμ hcf A 3).comp m.L) v) =
      center hμ hcf hL hr w a (M.J (coefficient b.residue.toLinearMap v)) :=
  mark_center_of_small hμ hcf M hL hr m.Lbase v

end UniqueCFT.Report.Projection
end
