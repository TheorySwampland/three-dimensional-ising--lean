module

public import StressTensor.Affine.Exchange.Motion
public import StressTensor.Affine.Exchange.Radius
public import StressTensor.Affine.Exchange.Tail

/-! The near part of a single physical column, after changing to a
concentric computation box. The sum is over exactly the displacement
mesh for the mode in question. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size size_nonneg)
open UniqueCFT.Report.Response.Block (owner owner_shift)
open UniqueCFT.Report.Seam (radius_mul)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)

def Mode.cut (m : Mode) (t k : ℕ) : ℕ := match m with
  | .grid => k*t
  | .upgrade => k

def retained (ν : CriticalState) (ρ : RealTest) (A : Tensor) (R : ℝ) (m : Mode)
    (s t : ℕ) (G : Reading) (k : ℕ) (x y : Site) :=
  if y ∈ core R ∧ latticeRadius (x-y) ≤ k*t then mainTerm ν ρ A R m s t G k x y else 0

variable {b s t k : ℕ} {R c : ℝ} {x y : Site}

theorem cut_iff (m : Mode) (ht : 0 < t) (i : Site) :
    i ∈ box (m.cut t k) ↔ latticeRadius (m.step t • i) ≤ k*t := by
  refine Iff.trans (show i ∈ box (m.cut t k) ↔ latticeRadius i ≤ m.cut t k from
    mem_box_iff_latticeRadius_le) ?_
  cases m
  · rw [Mode.step, Mode.cut, one_smul]
  rw [Mode.step, Mode.cut, radius_mul, mul_comm k t]
  exact (Nat.mul_le_mul_left_iff ht).symm

theorem Widths.near_rows (h : Widths R s t) (a : Radius b R t k c)
    (m : Mode) (hy : y ∈ core R) :
    (m.rows (outerBox R) s t y).filter (fun x => latticeRadius (x-y) ≤ k*t) =
      (box (m.cut t k)).image (fun i => m.step t • i + y) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx,hd⟩
    obtain ⟨i,he⟩ := rows_divisible m hx
    exact ⟨i,(cut_iff m h.odd'.pos i).mpr (by rw [he]; exact hd), by rw [he,sub_add_cancel]⟩
  rintro ⟨i,hi,rfl⟩
  have hd := (cut_iff m h.odd'.pos i).mp hi
  rw [add_sub_cancel_right]
  refine ⟨?_,hd⟩
  have hx : m.step t • i + y ∈ outerBox R := by
    apply a.translated_fits h.pos hy
    rw [mem_translate, add_sub_cancel_right]
    apply mem_box_iff_latticeRadius_le.mpr
    exact hd.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  cases m
  · exact footprint_subset _ h.odd.pos hx
  change t • i + y ∈ (centers (outerBox R) t y).image (fun j => y + t • j)
  refine Finset.mem_image.mpr ⟨i,Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨t • i + y,hx,?_⟩),add_comm _ _⟩
  rw [add_sub_cancel_right, ← zero_add (t • i), owner_shift h.odd'.pos, owner_zero h.odd'.pos,
    zero_add]

variable {ν : CriticalState} {A : Tensor} {G : Reading} {ρ : RealTest}
    {T : Finset Site} {K B p C : ℝ}

theorem retained_eq (h : Widths R s t) (a : Radius b R t k c)
    (m : Mode) (hy : y ∈ core R) :
    ∑ x ∈ m.rows (outerBox R) s t y, retained ν ρ A R m s t G k x y =
      response ν ρ R (fun i : ↥(box (m.cut t k)) => m.step t • i.val + y) y
        (fun i => shiftReading y (entry ν m (box (4*k*t)) s t A (m.step t • i.val))) G := by
  have he : Function.Injective (fun i : Site => m.step t • i + y) :=
    fun _ _ e => site_multiple_injective (m.step_pos h.odd'.pos) (add_right_cancel e)
  simp only [retained, hy, true_and]
  rw [← Finset.sum_filter, h.near_rows a m hy, Finset.sum_image he.injOn,
    ← Finset.sum_coe_sort (box (m.cut t k)), response]
  simp only [mainTerm, weight, add_sub_cancel_right]

theorem Decay.retained_le (hd : Decay ν A s t B) (h : Widths R s t)
    (a : Radius b R t k c) (gain : Gain ν b K p)
    (hc : WindowBound ρ C) (hT : Outside R T) (hg : SpinLocal T G) (m : Mode) (y : Site) :
    |∑ x ∈ m.rows (outerBox R) s t y, retained ν ρ A R m s t G k x y| ≤
      2*K*C*((t:ℝ)/R)^(p+2) * size ν G * (allowance B * m.mass t) := by
  by_cases hy : y ∈ core R
  · rw [retained_eq h a m hy]
    exact hd.column_bound m h.odd h.odd' gain hc h.pos h.barrier
      (Nat.mul_pos (by decide) a.count) a.layers hg (h.separated hy hT) _
  simp only [retained, hy, false_and, ite_false, Finset.sum_const_zero, abs_zero]
  have := gain.pos
  have := hc.nonneg
  have := size_nonneg ν G
  have := allowance_nonneg hd.nonneg
  have := m.mass_nonneg t
  have := h.pos
  positivity

end StressTensor.Affine.Exchange
end
