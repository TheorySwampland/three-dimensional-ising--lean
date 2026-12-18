module

public import StressTensor.Affine.Exchange.Count
public import StressTensor.Affine.Exchange.Error

/-! Sum the Taylor estimates and the remaining pairwise errors on their
respective meshes. The precision column is only counted on the t grid. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)

variable {R a b B C : ℝ} {s t : ℕ}

theorem weighted_sum {S : Finset Site} {F : Site → ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hs : a * S.card ≤ b) (hf : ∀ x ∈ S, |F x| ≤ B) :
    |a * ∑ x ∈ S, F x| ≤ b * B := by
  rw [abs_mul, abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hf)) ha).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs hB

theorem Widths.average_le (h : Widths R s t) (m : Mode)
    {F H : Site → Site → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : ∀ y, |∑ x ∈ m.rows (outerBox R) s t y, H x y| ≤ a * m.mass t)
    (he : ∀ y ∈ footprint (outerBox R) t, ∀ x ∈ m.rows (outerBox R) s t y,
      |F x y - H x y| ≤ b) :
    |average m (outerBox R) s t F| ≤
      27*(R/t)^3 * (27*a + 729*(R/t)^3*b) := by
  have hr := h.pos
  have hp := m.density_nonneg s
  refine weighted_sum (by positivity) (by positivity) h.columns ?_
  intro y hy
  have h₁ : |m.density s * ∑ x ∈ m.rows (outerBox R) s t y, H x y| ≤ 27 * a := by
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hh y) hp).trans
      ((by ring : m.density s * (a * m.mass t) = m.density s * m.mass t * a).trans_le
        (mul_le_mul_of_nonneg_right (h.relative m) ha))
  have h₂ := weighted_sum hp hb (h.rows_count m hy) (he y hy)
  rw [Finset.sum_sub_distrib, mul_sub, abs_sub_comm] at h₂
  have hu := (abs_sub _ _).trans (add_le_add h₁ h₂)
  rwa [sub_sub_cancel] at hu

variable {ν : CriticalState} {A : Tensor} {r k : ℕ} {p c J K E κ : ℝ}
    {ρ : RealTest} {T : Finset Site} {G : Reading}

theorem aggregate_le (h : Widths R s t) (a : Radius r R t k c) (gain : Gain ν r K p)
    (he : Exterior ν E R) (hE : 0 ≤ E) (hd : Decay ν A s t B) (hf : Distant ν A R s t c B)
    (hj : Moving ν A R s t J κ) (hJ : 0 ≤ J) (hc : WindowBound ρ C)
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8)
    (hT : Outside R T) (hg : SpinLocal T G) (m : Mode) :
    |average m (outerBox R) s t (term ν ρ A R m s t G)| ≤
      27 * (R/t)^3 * (27 * (2*K*C*allowance B * ((t:ℝ)/R)^(p+2) * size ν G) +
        729*(R/t)^3 * (3*C*E*pairConstant B c J * pairLoss R s t κ * size ν G)) := by
  have hK := gain.pos
  have hC := hc.nonneg
  have hG := size_nonneg ν G
  have hr := h.pos
  have := allowance_nonneg hd.nonneg
  have := pairConstant_nonneg hd.nonneg hJ c
  have := pairLoss_nonneg hr s t κ
  refine h.average_le m (H := retained ν ρ A R m s t G k) (by positivity) (by positivity) ?_
    (fun _ hy _ hx => error_entry h a he hE hd hf hj hJ hc hi hT hg m hy hx)
  exact fun y => (hd.retained_le h a gain hc hT hg m y).trans_eq (by ring)

def ColumnAt (ν : CriticalState) (A : Tensor) (R : ℝ) (s t : ℕ) (G : Reading) (B : ℝ) : Prop :=
  ∀ y ∈ innerBox R, |pairing ν (column ν (outerBox R)
    (level (label (outerBox R) t y) (low ν s t) (high ν s t))
    (origin (outerBox R) t y) (velocity A y)) G| ≤ B*((t:ℝ)/R)^4*size ν G

theorem correction_le (h : Widths R s t) (hc : WindowBound ρ C)
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8)
    (hB : 0 ≤ B) (hb : ColumnAt ν A R s t G B) :
    |correction ν (outerBox R) s t (motion ρ A R) G| ≤
      27 * (R/t)^3 * (C * B * ((t:ℝ)/R)^4 * size ν G) := by
  have hC := hc.nonneg
  have hG := size_nonneg ν G
  refine weighted_sum (by positivity) (by positivity) h.columns (fun y _ => ?_)
  rw [residual_weight, abs_mul]
  by_cases hy : y ∈ innerBox R
  · exact (mul_le_mul (weight_le hc R y) (hb y hy) (abs_nonneg _) hC).trans_eq (by ring)
  rw [weight_vanish h.pos hi hy, abs_zero, zero_mul]
  positivity

end StressTensor.Affine.Exchange
end
