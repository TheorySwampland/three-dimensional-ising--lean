module

public import UniqueCFT.Field.Coupling.Local
public import UniqueCFT.Entropy.Kosaki.GermReflection
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-! The sphere space is the intersection of the two local L² spaces
in the ambient magnetic law. Taking the intersection of closed subspaces
keeps both records completed with respect to this law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def inside (r : ℝ) : Set (Point 2) := {x | radius x < r}

def outside (r : ℝ) : Set (Point 2) := {x | r < radius x}

abbrev Ambient (μ : FieldLaw) := Lp ℝ 2 μ.toMeasure

def localSpace (μ : FieldLaw) (U : Set (Point 2)) : Submodule ℝ (Ambient μ) :=
  lpMeas ℝ ℝ (localField U) 2 μ.toMeasure

def sphere (μ : FieldLaw) : Submodule ℝ (Ambient μ) :=
  localSpace μ (inside 1) ⊓ localSpace μ (outside 1)

theorem closed_localSpace (μ : FieldLaw) (U : Set (Point 2)) :
    IsClosed (localSpace μ U : Set (Ambient μ)) :=
  isClosed_aestronglyMeasurable (localField_le _)

theorem closed_sphere (μ : FieldLaw) : IsClosed (sphere μ : Set (Ambient μ)) :=
  (closed_localSpace μ _).inter (closed_localSpace μ _)

instance sphere_complete (μ : FieldLaw) : CompleteSpace (sphere μ) :=
  (closed_sphere μ).completeSpace_coe

abbrev Space (μ : FieldLaw) := ↥(sphere μ)

theorem below_inside (μ : FieldLaw) : sphere μ ≤ localSpace μ (inside 1) := inf_le_left

theorem below_outside (μ : FieldLaw) : sphere μ ≤ localSpace μ (outside 1) := inf_le_right

end UniqueCFT.Radial
end
