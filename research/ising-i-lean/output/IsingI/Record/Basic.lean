module

public import IsingI.BubbleDefinition
public import NonGaussianQFT.Scale.LowRecord

/-! A historical maximum of the dyadic square bubble divided by a positive
power of its radius. We use only an upper bound for the outer shell. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A dyadic radius where the power-normalized square bubble dominates
its entire dyadic past. -/
structure IsBubbleRecord (ν : CriticalState) (δ : ℝ) (r : ℕ) : Prop where
  dyadic : ∃ k : ℕ, r = 2^k
  bound : ∀ k : ℕ, 2^k ≤ r →
    (∑ x ∈ box (2^k), spinCorrelation ν x ^ 2) ≤
      ((2 : ℝ)^k / r)^δ * (∑ x ∈ box r, spinCorrelation ν x ^ 2)

theorem IsBubbleRecord.pos {ν : CriticalState} {δ : ℝ} {r : ℕ} (h : IsBubbleRecord ν δ r) :
    0 < r := by
  obtain ⟨k, rfl⟩ := h.dyadic
  positivity

namespace Record

/-- The square bubble and its susceptibility normalization. -/
def bubble (ν : CriticalState) (r : ℕ) := ∑ x ∈ box r, spinCorrelation ν x ^ 2

def mass (ν : CriticalState) (r : ℕ) := boxSusceptibility ν r ^ 2 / (r : ℝ)^3

theorem bubble_nonneg (ν : CriticalState) (r : ℕ) : 0 ≤ bubble ν r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_pos (ν : CriticalState) {r : ℕ} (hr : 0 < r) : 0 < mass ν r :=
  div_pos (sq_pos_of_pos (ν.boxSusceptibility_pos r)) (by positivity)

theorem susceptibility_mono (ν : CriticalState) : Monotone (boxSusceptibility ν) := by
  intro s n hsn
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => ν.spinCorrelation_nonneg x)
  exact fun _ hx => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hsn)

/-- The outer shell between any two radii at ratio at most two costs at
most a fixed constant times the susceptibility mass at the larger radius. -/
theorem shell_bound (ν : CriticalState) {r n : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    (hn : n ≤ 2 * r) :
    bubble ν n ≤ 216 * mass ν n + bubble ν r := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hr.trans_le hrn)
  have hχ := ν.boxSusceptibility_pos n
  have hlo : (n : ℝ) / 2 ≤ (r : ℝ) := by
    have ht : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hn
    linarith
  have houter (x : Site) (hx : x ∈ box n \ box r) :
      spinCorrelation ν x ≤ 216 * boxSusceptibility ν n / (n : ℝ)^3 := by
    have hd : r ≤ latticeRadius x := le_of_not_ge fun h =>
      (Finset.mem_sdiff.mp hx).2 (mem_box_iff_latticeRadius_le.mpr h)
    calc
      _ ≤ axialCorrelation ν r :=
          (ν.selectionMMS.upper x).trans (ν.selectionMMS.antitone hd)
      _ ≤ 27 * boxSusceptibility ν r / (r : ℝ)^3 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact ν.selectionMMS.axial_cube_le r hr
      _ ≤ 27 * boxSusceptibility ν n / ((n : ℝ) / 2)^3 := by
        gcongr
        exact susceptibility_mono ν hrn
      _ = _ := by ring
  have hsub : box r ⊆ box n := fun _ hx =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hrn)
  unfold bubble
  rw [← Finset.sum_sdiff hsub]
  refine add_le_add_left ?_ _
  calc
    _ ≤ (216 * boxSusceptibility ν n / (n : ℝ)^3) *
        ∑ x ∈ box n \ box r, spinCorrelation ν x := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (houter x hx) (ν.spinCorrelation_nonneg x)
    _ ≤ (216 * boxSusceptibility ν n / (n : ℝ)^3) * boxSusceptibility ν n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun x _ _ => ν.spinCorrelation_nonneg x)
    _ = _ := by unfold mass; ring

end Record

open Record

/-- A geometric fraction of the bubble is already in the last shell at a
record. The resulting constant only depends on the exponent. -/
theorem exists_bubble_bound_of_bubbleRecord (ν : CriticalState) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, IsBubbleRecord ν δ r →
      (∑ x ∈ box r, spinCorrelation ν x ^ 2) ≤
        C * boxSusceptibility ν r ^ 2 / (r : ℝ)^3 := by
  let q := (1 / 2 : ℝ)^δ
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  have hpos : 0 < 1 - q := sub_pos.mpr hq'
  refine ⟨216 / (1 - q), by positivity, ?_⟩
  intro r h
  rw [div_mul_eq_mul_div, div_right_comm, le_div_iff₀ hpos]
  change bubble ν r * (1 - q) ≤ 216 * boxSusceptibility ν r ^ 2 / (r : ℝ)^3
  rw [mul_div_assoc]
  change bubble ν r * (1 - q) ≤ 216 * mass ν r
  obtain ⟨k, rfl⟩ := h.dyadic
  cases k with
  | zero =>
    simp only [pow_zero, mass, Nat.cast_one, one_pow, div_one]
    have hle : bubble ν 1 ≤ boxSusceptibility ν 1 ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun x _ => ν.spinCorrelation_nonneg x)
    nlinarith only [hle, bubble_nonneg ν 1, mul_nonneg (bubble_nonneg ν 1) hq.le]
  | succ k =>
    have hk : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    have hh : bubble ν (2^k) ≤ q * bubble ν (2^(k+1)) := by
      have he : (2 : ℝ)^k / (↑(2^(k+1) : ℕ) : ℝ) = 1 / 2 := by
        push_cast
        rw [pow_succ]
        field_simp
      have hb := h.bound k hk
      rw [he] at hb
      exact hb
    have hs := shell_bound ν (by positivity) hk (by rw [pow_succ, mul_comm])
    linarith only [hh, hs]

end IsingI
end
