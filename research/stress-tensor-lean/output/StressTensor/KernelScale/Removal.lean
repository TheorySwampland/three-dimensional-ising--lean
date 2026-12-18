module

public import StressTensor.KernelScale.Face
public import StressTensor.KernelScale.Projection
import UniqueCFT.Field.Coupling.DenseUniv
import Mathlib.Tactic.Linarith

/-! The completed magnetic records are unchanged by removal of any
finite set of cubical surfaces. No density on those surfaces is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling (localField_univ)
open UniqueCFT.Radial (localSpace_mono)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- One plane for each element of a finite family. Repeated planes are harmless. -/
theorem erase_family (hμ : IsSubsequentialScalingLimit ν p a μ)
    {ι : Type*} (U : Set (Point 2)) (s : Finset ι) (d : ι → Fin 3) (b : ι → ℝ) :
    space μ U ≤ space μ (U ∩ {x | ∀ i ∈ s, x (d i) ≠ b i}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact localSpace_mono μ fun _ hx => ⟨hx, by simp⟩
  | @insert i s _ ih =>
    refine (ih.trans (erase_coordinate hμ _ (d i) (b i))).trans (localSpace_mono μ ?_)
    rintro x ⟨⟨hx, he⟩, hi⟩
    refine ⟨hx, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact he j hj

/-- Excise all six affine planes bounding the cube. -/
theorem erase_boundary (hμ : IsSubsequentialScalingLimit ν p a μ)
    (U : Set (Point 2)) (c : Point 2) {m : ℝ} (hm : 0 < m) :
    space μ (U ∩ (Metric.ball c m ∪ {x | m < ‖x - c‖})) = space μ U := by
  refine le_antisymm (localSpace_mono μ Set.inter_subset_left) ?_
  have hu := erase_family hμ U (Finset.univ : Finset (Fin 3)) id (fun i => c i + m)
  refine (hu.trans (erase_family hμ _ (Finset.univ : Finset (Fin 3)) id (fun i => c i - m))).trans (localSpace_mono μ ?_)
  rintro x ⟨⟨hx, hup⟩, hlo⟩
  refine ⟨hx, ?_⟩
  by_cases h : m < ‖x - c‖
  · exact Or.inr h
  left
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hm]
  intro i
  have hi := (pi_norm_le_iff_of_nonneg hm.le).mp (not_lt.mp h) i
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_le] at hi
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_lt]
  constructor
  · exact lt_of_le_of_ne hi.1 (fun he => hlo i (Finset.mem_univ i) (show x i = c i - m by
      linarith only [he]))
  · exact lt_of_le_of_ne hi.2 (fun he => hup i (Finset.mem_univ i) (show x i = c i + m by
      linarith only [he]))

theorem dense_off_boundary_center (hμ : IsSubsequentialScalingLimit ν p a μ)
    (c : Point 2) {m : ℝ} (hm : 0 < m) :
    space μ (Metric.ball c m ∪ {x | m < dist x c}) = ⊤ := by
  simp only [dist_eq_norm]
  have h := erase_boundary hμ Set.univ c hm
  rw [Set.univ_inter] at h
  rw [h, space, localField_univ]
  exact top_unique fun x _ => mem_lpMeas_self μ.toMeasure x

theorem dense_off_boundary (hμ : IsSubsequentialScalingLimit ν p a μ)
    {m : ℝ} (hm : 0 < m) :
    space μ (Metric.ball 0 m ∪ {x | m < ‖x‖}) = ⊤ := by
  simpa only [dist_zero_right] using dense_off_boundary_center hμ 0 hm

end StressTensor.KernelScale
end
