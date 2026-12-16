module

public import UniqueCFT.Lattice.Signed.Statement
public import UniqueCFT.Lattice.Mixing.Unrestricted
public import UniqueCFT.Lattice.Report.Microscopic

/-!
# Cylinder coordinates of a signed covariance

All finite patterns have positive mass. Spin reversal preserves their
individual probabilities and acts on the joint table by reversing both
patterns at once.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Entropy MeasureTheory
open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {U V : Finset Site}

def reversePattern (u : Pattern U) : Pattern U := fun i => !u i

def patternInd (u : Pattern U) := (cylinder u).indicator (1 : SpinConfiguration → ℝ)

theorem reversePattern_reverse (u : Pattern U) : reversePattern (reversePattern u) = u := by
  funext i
  simp [reversePattern]

theorem patternInd_local (u : Pattern U) : SpinLocal U (patternInd u) :=
  (Transfer.cylinder_local u).indicator

theorem patternInd_nonneg (u : Pattern U) (σ : SpinConfiguration) : 0 ≤ patternInd u σ := by
  rw [patternInd,Set.indicator_apply]
  split <;> simp

theorem patternInd_flip (u : Pattern U) (σ : SpinConfiguration) :
    patternInd u (fun x => !σ x) = patternInd (reversePattern u) σ := by
  have he : (fun x => !σ x) ∈ cylinder u ↔ σ ∈ cylinder (reversePattern u) := by
    change reversePattern (readPattern U σ) = u ↔ readPattern U σ = reversePattern u
    constructor
    · intro h
      rw [← h,reversePattern_reverse]
    · intro h
      rw [h,reversePattern_reverse]
  simp only [patternInd,Set.indicator_apply,he,Pi.one_apply]

variable (ν : CriticalState)

theorem patternInd_mean (u : Pattern U) :
    (∫ σ, patternInd u σ ∂ν.val.toMeasure) = ν.val.toMeasure.real (cylinder u) :=
  integral_indicator_one (measurableSet_cylinder u)

theorem patternInd_abs (u : Pattern U) :
    (∫ σ, |patternInd u σ| ∂ν.val.toMeasure) = ν.val.toMeasure.real (cylinder u) := by
  simp only [abs_of_nonneg (patternInd_nonneg _ _),patternInd_mean]

theorem patternInd_joint (u : Pattern U) (v : Pattern V) :
    (∫ σ, patternInd u σ * patternInd v σ ∂ν.val.toMeasure) =
      ν.val.toMeasure.real (cylinder u ∩ cylinder v) := by
  rw [← integral_indicator_one ((measurableSet_cylinder u).inter (measurableSet_cylinder v))]
  apply integral_congr_ae
  filter_upwards with σ
  by_cases hu : σ ∈ cylinder u <;> by_cases hv : σ ∈ cylinder v <;>
    simp [patternInd,hu,hv]

theorem pattern_mass_flip (u : Pattern U) :
    ν.val.toMeasure.real (cylinder (fun i => !u i)) = ν.val.toMeasure.real (cylinder u) := by
  have he := (patternInd_local u).integral_reversal ν
  simp only [patternInd_flip,patternInd_mean] at he
  exact he

theorem pattern_joint_flip (u : Pattern U) (v : Pattern V) :
    ν.val.toMeasure.real (cylinder (reversePattern u) ∩ cylinder (reversePattern v)) =
      ν.val.toMeasure.real (cylinder u ∩ cylinder v) := by
  have he := ((patternInd_local u).mono (Finset.subset_union_left (s₂ := V))).mul
    ((patternInd_local v).mono Finset.subset_union_right)
  have ht := he.integral_reversal ν
  simp only [patternInd_flip,patternInd_joint] at ht
  exact ht

theorem pattern_joint_flip_left (u : Pattern U) (v : Pattern V) :
    ν.val.toMeasure.real (cylinder (reversePattern u) ∩ cylinder v) =
      ν.val.toMeasure.real (cylinder u ∩ cylinder (reversePattern v)) := by
  simpa only [reversePattern_reverse] using pattern_joint_flip ν u (reversePattern v)

theorem patternInd_cov (u : Pattern U) (v : Pattern V) :
    spinCov ν (patternInd u) (patternInd v) =
    ν.val.toMeasure.real (cylinder u ∩ cylinder v) -
      ν.val.toMeasure.real (cylinder u) * ν.val.toMeasure.real (cylinder v) := by
  rw [spinCov,patternInd_joint,patternInd_mean,patternInd_mean]

end UniqueCFT.Mixing
end
