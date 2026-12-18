module

public import StressTensor.Affine.Rotated.Full
public import StressTensor.Affine.Exchange.Radius
public import StressTensor.Affine.Exchange.RowTail

/-! Reindex the retained centers of a rotated row over the ordinary
displacement mesh. Every nearby center occurs exactly once irrespective
of the commensurable orientation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Sharp (amplitude)
open UniqueCFT.Report.Response (size size_nonneg)
open Exchange
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)

variable {s : ℕ} (f : Frame s)

def retained (ν : CriticalState) (ρ : RealTest) (A : Tensor) (R : ℝ)
    (G : Reading) (k : ℕ) (x y : Site) :=
  if y ∈ core R ∧ latticeRadius (x-y) ≤ k*s then
    (weight ρ R x - weight ρ R y) *
      pairing ν (shiftReading y (f.row ν (box (4*k*s)) (amplitude ν s) A (x-y))) G
  else 0

variable {b k : ℕ} {R c : ℝ} {y : Site} {ν : CriticalState} {A : Tensor}
    {G : Reading} {ρ : RealTest} {T : Finset Site} {K B p C : ℝ}

theorem near_rows (h : Widths R s s) (a : Radius b R s k c) (hy : y ∈ core R) :
    (f.footprint (outerBox R)).filter (fun x => latticeRadius (x-y) ≤ k*s) =
      (box (k*s)).image (fun i => i + y) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_,hd⟩
    exact ⟨x-y, mem_box_iff_latticeRadius_le.mpr hd, sub_add_cancel _ _⟩
  rintro ⟨i,hi,rfl⟩
  have hd := mem_box_iff_latticeRadius_le.mp hi
  rw [add_sub_cancel_right]
  refine ⟨f.footprint_subset _ h.odd.pos (a.translated_fits h.pos hy ?_), hd⟩
  rw [mem_translate, add_sub_cancel_right]
  exact mem_box_iff_latticeRadius_le.mpr
    (hd.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))))

theorem retained_eq (h : Widths R s s) (a : Radius b R s k c) (hy : y ∈ core R) :
    ∑ x ∈ f.footprint (outerBox R), f.retained ν ρ A R G k x y =
      response ν ρ R (fun i : ↥(box (k*s)) => i.val + y) y
        (fun i => shiftReading y (f.row ν (box (4*k*s)) (amplitude ν s) A i.val)) G := by
  have he : Function.Injective (fun i : Site => i + y) := fun _ _ e => add_right_cancel e
  simp only [retained, hy, true_and]
  rw [← Finset.sum_filter, f.near_rows h a hy, Finset.sum_image he.injOn,
    ← Finset.sum_coe_sort (box (k*s)), response]
  simp only [Exchange.weight, add_sub_cancel_right]

theorem retained_le (hd : RowDecay ν s B (fun D => f.row ν D (amplitude ν s) A))
    (h : Widths R s s) (a : Radius b R s k c) (gain : Gain ν b K p)
    (hc : WindowBound ρ C) (hT : Outside R T) (hg : SpinLocal T G) (y : Site) :
    |∑ x ∈ f.footprint (outerBox R), f.retained ν ρ A R G k x y| ≤
      2*K*C*((s:ℝ)/R)^(p+2) * size ν G * (allowance B * (s:ℝ)^3) := by
  by_cases hy : y ∈ core R
  · rw [f.retained_eq h a hy]
    exact hd.column_bound (fun r L => f.column ν (amplitude ν s) r h.odd A L)
      h.odd.pos gain hc h.pos h.barrier (Nat.mul_pos (by decide) a.count)
      a.layers hg (h.separated hy hT) _
  simp only [retained, hy, false_and, ite_false, Finset.sum_const_zero, abs_zero]
  have := gain.pos
  have := hc.nonneg
  have := size_nonneg ν G
  have := allowance_nonneg hd.nonneg
  have := h.pos
  positivity

end StressTensor.Affine.Rotated.Frame
end
