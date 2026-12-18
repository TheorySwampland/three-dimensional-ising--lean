module

public import StressTensor.Affine.Exchange.Spatial
public import StressTensor.Affine.Exchange.Window

/-! The four deterministic settings pay for a full pair of priority
increments. At two different radii the column replacement alone has the
required cancellation. The row difference costs a factor of two. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open Filter QFTModel.Ising3D Locality
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {A : Tensor} {s t : ℕ} {B C α c R : ℝ}

private theorem twelfth {d X : ℝ} (hd : 0 < d) (h : X ≤ B * d^(-(12:ℝ))) :
    d^12 * X ≤ B := by
  rw [Real.rpow_neg hd.le, Real.rpow_ofNat, ← div_eq_mul_inv] at h
  exact (le_div_iff₀' (by positivity)).mp h

private theorem distant_loss {d : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hR : 0 < R)
    (ht : 0 < t) (hd : c*R ≤ d) :
    B * (1+d/t)^(-(12:ℝ)) ≤ B * (c⁻¹)^10 * ((t:ℝ)/R)^10 := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hu : (1+d/t)⁻¹ ≤ c⁻¹*((t:ℝ)/R) := by
    rw [← div_eq_inv_mul]
    field_simp
    linarith only [hd, Nat.cast_nonneg (α := ℝ) t]
  have hh : 1 ≤ 1+d/t := le_add_of_nonneg_right (by positivity)
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hB
  calc
    _ ≤ ((1+d/t)^10)⁻¹ := by gcongr; norm_num
    _ = ((1+d/t)⁻¹)^10 := (inv_pow _ _).symm
    _ ≤ _ := by gcongr

variable (p q : Frame t) (m : Mode)

theorem row_decay (ht : 0 < t) (hd : Dosed ν s t α) (hB : 0 ≤ B) (hC : 2*B ≤ C)
    (hs : Spatial ν A t α 27 12 B) (hr : Shrink ν A t α 27 12 B) :
    RowDecay ν t C (p.row ν m s q A) := by
  have hle : B ≤ C := by linarith
  have hp : 0 < (t:ℝ) := by positivity
  refine ⟨hB.trans hle,?_,?_⟩
  · intro n hn x
    have hl : (t:ℝ) ≤ ((n*t:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hn)
    rcases le_or_gt (latticeRadius (x-0):ℝ) (16*((n*t:ℕ):ℝ)) with hx|hx
    · have hu := coupled_spatial p q m hd hs hl
        (Or.inl (centered_window (n*t))) hx (z := 0) (by simp)
      rw [offset, Unit.norm_location hp]
      exact (twelfth (by positivity) hu).trans hle
    rw [Frame.row, absent_row p q m ν s 0 _ (far_from_center hl hx)]
    simpa only [size, Pi.zero_apply, abs_zero, MeasureTheory.integral_zero, mul_zero]
      using hB.trans hle
  intro n hn x _ y l hy h
  have hn' : 0 < n := by omega
  have hl : (t:ℝ) ≤ ((n*t:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hn')
  have hu := coupled_shrink p q m hd hr h hl (le_max_left ..) (shifted_window hy h)
    (centered_window (n*t)) x
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hp.ne', ← mul_assoc] at hu
  exact (twelfth (by positivity) hu).trans hC

theorem pair_distant (ht : 0 < t) (hd : Dosed ν s t α) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : B*(c⁻¹)^10 ≤ C) (hR : 64*(t:ℝ) ≤ R)
    (hs : Spatial ν A t α 27 12 B) : PairDistant ν A R s t c C p q m := by
  intro x y hx hy hxy hf z hz
  have ht' : 0 < (t:ℝ) := by positivity
  have hr : 0 < R := by linarith
  have hw : Window (outerBox R) y (R/8) ∨ Window (outerBox R) x (R/8) :=
    hxy.elim (fun h => Or.inr (calculation_window hr h))
      (fun h => Or.inl (calculation_window hr h))
  have hu : (latticeRadius (x-y):ℝ) ≤ 16*(R/8) := by
    linarith only [triangle_origin x y, radius_of_mem (by positivity) hx,
      radius_of_mem (by positivity) hy, hr]
  exact (coupled_spatial p q m hd hs (by linarith) hw hu hz).trans
    ((distant_loss hB hc hr ht hf).trans (mul_le_mul_of_nonneg_right hC (by positivity)))

theorem frame_bound {ν : CriticalState} {A : Tensor}
    (h : ∀ α : ℝ, 0 < α → Estimates ν A α 27) : FrameBound ν A := by
  obtain ⟨α,hα,hd⟩ := exists_dosed ν
  obtain ⟨B,hB,hb⟩ := h α hα 12 (by norm_num)
  intro c hc
  let C := max (2*B) (B*(c⁻¹)^10)
  refine ⟨C,le_max_of_le_left (by positivity),?_⟩
  filter_upwards [hb] with t ht s hs hst hu p q m
  have hd' := hd s t hs hst hu
  exact ⟨row_decay p q m (hs.trans_le hst) hd' hB.le (le_max_left ..) ht.1 ht.2,
    fun _ hR => pair_distant p q m (hs.trans_le hst) hd' hB.le hc (le_max_right ..) hR ht.1⟩

end StressTensor.Affine.Exchange
end
