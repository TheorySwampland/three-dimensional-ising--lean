module

public import StressTensor.Spin.Shift.Prediction
import UniqueCFT.Lattice.Report.Response.Block.Compact
import UniqueCFT.Lattice.Signed.Proof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A quantitative continuity estimate for a single microscopic spin against
an arbitrary remote observable. The leading magnetic response cancels
before taking absolute values. No assumption on the continuum limit enters. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Report.Response
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable {ν : CriticalState} {b r R : ℕ} {u v : Site} {S : Finset Site}
    {H : SpinConfiguration → ℝ} {A C K ζ : ℝ} {L : Functional}

/-- The prediction of an inner spin costs one arm at twice the radius.
Only a bounded ratio of scales is used. -/
theorem inner_bound (ν : CriticalState) :
    ∃ A > 0, ∀ r : ℕ, 0 < r → size ν (prediction ν r 0) ≤ A * arm ν (2*r) := by
  obtain ⟨E, he, hE⟩ := exists_inner_bound ν
  obtain ⟨D, hd, hD⟩ := Block.exists_axial ν
  refine ⟨E * (Real.sqrt D * 2), by positivity, fun r hr => ?_⟩
  have h := Block.arm_ratio hD hd hr (show 0 < (2 : ℕ) by decide)
  rw [Nat.mul_comm r 2, Nat.cast_ofNat] at h
  rw [mul_assoc]
  exact (hE r hr).trans (mul_le_mul_of_nonneg_left h he.le)

private theorem one_error (hL : Magnetic ν L K) (hd : SignedDeterminant ν)
    (h : Principal ν L b C ζ) (hb : 0 < b) (hc : 0 < C)
    (hr : 0 < r) (hR : b*(2*r) ≤ R) (hu : latticeRadius u ≤ r)
    (hS : ∀ i ∈ S, R ≤ latticeRadius i) (hH : SpinLocal S H)
    (hp : size ν (prediction ν r 0) ≤ A * arm ν (2*r)) :
    |(∫ σ, spinValue σ u * H σ ∂ν.val.toMeasure) - L (prediction ν r 0) * central ν H| ≤
      C * (2:ℝ)^ζ * A * ((r:ℝ) / R)^ζ * arm ν R * size ν H := by
  have hu' := arm_pos ν (2*r)
  have hv := arm_pos ν R
  have hsize := size_nonneg ν H
  refine (common_term hL hd h hb hr hR hu hS hH).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ C * (((2*r : ℕ) : ℝ) / R)^ζ * (arm ν R / arm ν (2*r)))) hsize).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
  field_simp

/-- Compare two spins in the same inner box. Both predictions have
the same leading term even when their shells intersect. -/
theorem difference_bound (hL : Magnetic ν L K) (hd : SignedDeterminant ν)
    (h : Principal ν L b C ζ) (hb : 0 < b) (hc : 0 < C)
    (hr : 0 < r) (hR : b*(2*r) ≤ R) (hu : latticeRadius u ≤ r) (hv : latticeRadius v ≤ r)
    (hS : ∀ i ∈ S, R ≤ latticeRadius i) (hH : SpinLocal S H)
    (hp : size ν (prediction ν r 0) ≤ A * arm ν (2*r)) :
    |∫ σ, (spinValue σ u - spinValue σ v) * H σ ∂ν.val.toMeasure| ≤
      (2 * C * (2:ℝ)^ζ * A) * ((r:ℝ) / R)^ζ * arm ν R * size ν H := by
  have h₁ := one_error hL hd h hb hc hr hR hu hS hH hp
  have h₂ := one_error hL hd h hb hc hr hR hv hS hH hp
  have hi (x : Site) : Integrable (fun σ => spinValue σ x * H σ) ν.val.toMeasure :=
    ((spin_local x).product hH).integrable ν.val
  simp only [sub_mul, integral_sub (hi u) (hi v)]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

/-- Absolute shift bound at an arbitrary centre in the original critical
state. Only the first absolute moment of the exterior test is charged. -/
theorem shift (ν : CriticalState) :
    ∃ (b : ℕ) (C ζ : ℝ), 0 < b ∧ 0 < C ∧ 0 < ζ ∧
      ∀ r R : ℕ, 0 < r → b * r ≤ R → ∀ x y : Site, latticeRadius (y-x) ≤ r →
        ∀ (S : Finset Site) (H : SpinConfiguration → ℝ), SpinLocal S H →
          (∀ w ∈ S, R ≤ latticeRadius (w-x)) →
          |∫ σ, (spinValue σ x - spinValue σ y) * H σ ∂ν.val.toMeasure| ≤
            C * ((r : ℝ) / R)^ζ * arm ν R * size ν H := by
  obtain ⟨L,K,hL⟩ := exists_magnetic ν
  have hd := signedDeterminant ν
  obtain ⟨b,C,ζ,hb,hc,hζ,h⟩ := hL.principal hd
  obtain ⟨A,ha,hA⟩ := inner_bound ν
  refine ⟨b*2, 2*C*(2:ℝ)^ζ*A, ζ, by omega, by positivity, hζ, ?_⟩
  intro r R hr hR x y hy S H hH hS
  have he : ∀ i ∈ translate (-x) S, R ≤ latticeRadius i := by
    intro i hi
    rw [mem_translate, sub_neg_eq_add] at hi
    simpa only [add_sub_cancel_right] using hS _ hi
  rw [Nat.mul_assoc] at hR
  have hu : latticeRadius (0 : Site) ≤ r := (latticeRadius_eq_zero.mpr rfl).le.trans (Nat.zero_le _)
  have hdiff := difference_bound hL hd h (by omega) hc hr hR hu hy he (hH.shift (-x)) (hA r hr)
  rw [size_shift ν hH] at hdiff
  have hl : SpinLocal ({x,y} : Finset Site) (fun σ => spinValue σ x - spinValue σ y) := by
    intro σ τ e
    simp only [spinValue, e x (by simp), e y (by simp)]
  have ht := (hl.product hH).integral_translate ν (-x)
  rw [← ht]
  simpa only [shiftReading, spinValue, add_neg_cancel, sub_eq_add_neg] using hdiff

end StressTensor.Spin
end
