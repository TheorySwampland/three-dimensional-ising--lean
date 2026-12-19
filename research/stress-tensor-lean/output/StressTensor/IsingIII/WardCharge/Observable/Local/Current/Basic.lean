module

public import QFTInfra.Foundation.Minkowski
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import OSReconstruction.SCV.SchwartzExternalProduct

/-! Test currents paired against a fixed compactly supported local insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Current

open Filter MeasureTheory
open QFTInfra.Foundation (Point)
open scoped Topology SchwartzMap ContDiff

abbrev Time := 𝓢(ℝ, ℝ)
abbrev Space := 𝓢(Fin 2 → ℝ, ℝ)
abbrev Test := 𝓢(Point 2, ℂ)
abbrev Functional := Fin 3 → Test →ₗ[ℂ] ℂ

abbrev «partial» (i : Fin 3) (f : Test) : Test :=
  LineDeriv.lineDerivOp (Pi.single i 1 : Point 2) f

theorem partial_apply (i : Fin 3) (f : Test) (x : Point 2) :
    «partial» i f x = lineDeriv ℝ f x (Pi.single i 1) :=
  SchwartzMap.lineDerivOp_apply _ _ _

/-- Weak conservation in time-first coordinates. -/
def Conserved (J : Functional) : Prop :=
  ∀ f : Test, HasCompactSupport ⇑f →
    J 0 («partial» 0 f) = ∑ i : Fin 2, J i.succ («partial» i.succ f)

/-- A current commutator vanishes at spacelike separation from the local slot. -/
def LocalOn (J : Functional) (C : Set (Point 2)) : Prop :=
  ∀ f : Test, HasCompactSupport ⇑f →
    (∀ y ∈ tsupport ⇑f, ∀ x ∈ C, QFTInfra.Foundation.Minkowski.Spacelike (y - x)) →
    ∀ i, J i f = 0

def window (h : Time) (η : Space) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)).symm
    (SCV.schwartzExternalProduct (SchwartzMap.postcompCLM Complex.ofRealCLM h)
      (SchwartzMap.postcompCLM Complex.ofRealCLM η))

theorem window_apply (h : Time) (η : Space) (y : Point 2) :
    window h η y = (h (y 0) : ℂ) * η (Fin.tail y) := rfl

/-- The spatial cutoff equals one around the causal shadow throughout
the time band, including its endpoints. -/
def Covers (C : Set (Point 2)) (I : Set ℝ) (η : Space) : Prop :=
  ∀ x ∈ C, ∀ y : Point 2, y 0 ∈ I → ¬ QFTInfra.Foundation.Minkowski.Spacelike (y - x) →
    (η : (Fin 2 → ℝ) → ℝ) =ᶠ[𝓝 (Fin.tail y)] fun _ => 1

structure Admissible (C : Set (Point 2)) (h : Time) (η : Space) : Prop where
  time : HasCompactSupport ⇑h
  space : HasCompactSupport ⇑η
  mass : (∫ t, h t) = 1
  covers : Covers C (tsupport ⇑h) η

end StressTensor.IsingIII.WardCharge.Observable.Local.Current
end
