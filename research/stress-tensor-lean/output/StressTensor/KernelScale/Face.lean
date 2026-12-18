module

public import StressTensor.KernelScale.Basic
public import UniqueCFT.Field.Coupling.RigidLaw
public import UniqueCFT.Field.PlaneRemovalCylinder
import UniqueCFT.Entropy.Planar.PullEvent
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Erasing any coordinate plane preserves the completed record space.
Move the selected plane to time zero and pull the approximants back,
retaining the original support bound throughout. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.Coupling UniqueCFT.Entropy.Planar
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private def straighten (d : Fin 3) (b : ℝ) : Rigid where
  Q := (Equiv.swap 0 d).permMatrix ℝ
  orthogonal := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  shift := Pi.single 0 (-b)

private theorem straighten_axis (d : Fin 3) (b : ℝ) (x : Point 2) :
    (straighten d b).motion x 0 = x d - b := by
  rw [Rigid.motion_apply]
  simp [straighten, Matrix.permMatrix_mulVec, sub_eq_add_neg]

/-- Compact tests avoiding a prescribed affine coordinate plane approximate
each compact test under any critical subsequential field law. -/
theorem erase_coordinate_ae (hμ : IsSubsequentialScalingLimit ν p a μ)
    (d : Fin 3) (b : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ g : ℕ → RealTest, (∀ n, HasCompactSupport ⇑(g n) ∧ tsupport ⇑(g n) ⊆ tsupport ⇑f ∧
      ∀ x ∈ tsupport ⇑(g n), x d ≠ b) ∧
      ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun n => ω (g n)) atTop (𝓝 (ω f)) := by
  let r := straighten d b
  have hp : ⇑(r.push f) = ⇑f ∘ r.motion.symm := funext (r.push_apply f)
  have hc : HasCompactSupport ⇑(r.push f) := by rw [hp]; exact hf.comp_homeomorph _
  obtain ⟨g, hg, hl⟩ := exists_plane_removal_ae hμ _ hc
  refine ⟨fun n => r.pull (g n), fun n => ⟨r.pull_compact (hg n).1, ?_, ?_⟩, ?_⟩
  · have he : ⇑(r.pull (g n)) = ⇑(g n) ∘ r.motion := funext (r.pull_apply _)
    rw [he, tsupport_comp_eq_preimage]
    have hi := (hg n).2.1
    rw [hp, tsupport_comp_eq_preimage] at hi
    intro x hx
    have h : r.motion.symm (r.motion x) ∈ tsupport ⇑f := hi hx
    simpa only [Homeomorph.symm_apply_apply] using h
  · have he : ⇑(r.pull (g n)) = ⇑(g n) ∘ r.motion := funext (r.pull_apply _)
    rw [he, tsupport_comp_eq_preimage]
    intro x hx heq
    apply (hg n).2.2 _ hx
    exact (straighten_axis d b x).trans (sub_eq_zero.mpr heq)
  · filter_upwards [(r.preserving hμ).quasiMeasurePreserving.ae hl] with ω hω
    simpa only [Rigid.sample_apply, Rigid.pull_push] using hω

/-- Erasure also holds in a restricted region. In particular we may
iterate this lemma without restoring any previously deleted face. -/
theorem erase_coordinate (hμ : IsSubsequentialScalingLimit ν p a μ)
    (U : Set (Point 2)) (d : Fin 3) (b : ℝ) :
    space μ U ≤ space μ (U ∩ {x | x d ≠ b}) := by
  have had : Adapted μ.toMeasure (localField (U ∩ {x | x d ≠ b})) (localField U) id := by
    rw [adapted_iff]
    refine iSup_le fun f => iSup_le fun hf => iSup_le fun hu => ?_
    obtain ⟨g, hg, hl⟩ := erase_coordinate_ae hμ d b f hf
    have hm (j : ℕ) : AEStronglyMeasurable[localField (U ∩ {x | x d ≠ b})]
        (fun ω : TemperedField => ω (g j)) μ.toMeasure := by
      exact (measurable_eval (V := U ∩ {x | x d ≠ b}) (hg j).1
        (fun x hx => ⟨hu ((hg j).2.1 hx), (hg j).2.2 x hx⟩)).aestronglyMeasurable
    have ha := adapted_limit hm hl
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ha.stronglyMeasurable_mk.measurable hs, ?_⟩
    filter_upwards [ha.ae_eq_mk] with ω hω
    change ω f ∈ s ↔ ha.mk _ ω ∈ s
    rw [← hω]
  intro x hx
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr (had.pull (MeasurePreserving.id _)
    (mem_lpMeas_iff_aestronglyMeasurable.mp hx))

end StressTensor.KernelScale
end
