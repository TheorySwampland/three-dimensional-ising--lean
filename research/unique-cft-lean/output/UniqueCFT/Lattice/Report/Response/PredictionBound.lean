module

public import UniqueCFT.Lattice.Report.Response.Prediction
public import UniqueCFT.Lattice.Mixing.Unrestricted
import NonGaussianQFT.Mirror.MMS
import NonzeroQFT.FreeSpin
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A central prediction costs one magnetic arm. A remote prediction
costs the full two-point function divided by the arm at the shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Transfer (shell mem_shell)

variable (ν : CriticalState)

/-- Scale of one arm in the axial normalization. -/
def arm (ν : CriticalState) (r : ℕ) := Real.sqrt (axialCorrelation ν r)

theorem arm_pos (r : ℕ) : 0 < arm ν r := Wiring.sqrt_axial_pos ν r

theorem arm_sq (r : ℕ) : arm ν r ^ 2 = axialCorrelation ν r :=
  Real.sq_sqrt (Real.sqrt_pos.mp (Wiring.sqrt_axial_pos ν r)).le

theorem arm_anti : Antitone (arm ν) := fun _ _ h => Real.sqrt_le_sqrt (ν.axial_antitone h)

/-- First absolute moment in the infinite-volume critical state. -/
def size (ν : CriticalState) (F : SpinConfiguration → ℝ) :=
  ∫ σ, |F σ| ∂ν.val.toMeasure

theorem size_nonneg (F : SpinConfiguration → ℝ) : 0 ≤ size ν F :=
  integral_nonneg fun _ => abs_nonneg _

theorem size_sign {F : SpinConfiguration → ℝ} (h : ∀ σ, |F σ| = 1) : size ν F = 1 := by
  simp [size,h]

theorem shell_subset_box (r : ℕ) : shell 0 r ⊆ box r := by
  intro x hx
  rw [mem_shell, sub_zero] at hx
  exact mem_box_iff_latticeRadius_le.mpr hx.le

theorem spin_abs (σ : SpinConfiguration) (y : Site) : |spinValue σ y| = 1 := by
  cases h : σ y <;> simp [spinValue,h]

theorem exists_inner_bound :
    ∃ A > 0, ∀ r : ℕ, 0 < r → size ν (prediction ν r 0) ≤ A * arm ν r := by
  obtain ⟨b,C,_,hc,h⟩ := exists_unrestricted_exterior ν
  obtain ⟨D,hd,hd'⟩ := Wiring.exists_ratio_le_axial ν
  have hb := arm_pos ν b
  let A := max (C * D / arm ν 1) (1 / arm ν b)
  have ha : 0 < A := (one_div_pos.mpr hb).trans_le (le_max_right _ _)
  refine ⟨A,ha,?_⟩
  intro r hr
  obtain ⟨H,hH,hs,he⟩ := prediction_test ν r 0
  unfold size
  rw [he]
  apply (le_abs_self _).trans
  by_cases hh : b ≤ r
  · have hc' := h 0 1 r zero_lt_one (by simpa only [mul_one] using hh)
      {0} (shell 0 r)
      (fun x hx => by rw [Finset.mem_singleton.mp hx, sub_zero, latticeRadius_eq_zero.mpr rfl]; decide)
      (fun x hx => (mem_shell.mp hx).ge) _ _ (spin_local 0) hH 0 (.inl rfl)
    rw [spin_mixing_iff ν (spin_local 0) hH,ν.integral_spinValue,zero_mul,sub_zero,
      Real.rpow_zero,mul_one] at hc'
    simp only [spin_abs,hs,integral_const,probReal_univ,one_smul,mul_one] at hc'
    apply hc'.trans
    apply (mul_le_mul_of_nonneg_left (hd' 1 r zero_lt_one hr) hc.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (show C * D / arm ν 1 ≤ A from le_max_left _ _) (arm_pos ν r).le)
    unfold arm
    exact le_of_eq (by ring)
  · apply abs_integral_le_integral_abs.trans
    simp only [abs_mul, spin_abs, hs, integral_const, probReal_univ, one_smul, mul_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 1 / arm ν b ≤ A from le_max_right _ _) (arm_pos ν r).le)
    rw [one_div, le_inv_mul_iff₀ hb, mul_one]
    exact arm_anti ν (le_of_not_ge hh)

theorem exists_outer_bound :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧ ∀ R : ℕ, 0 < R →
      ∀ y, b*R + b*1 ≤ latticeRadius y →
        size ν (prediction ν R y) ≤ C / arm ν R * spinCorrelation ν y := by
  obtain ⟨b,C,hb,hc,h⟩ := exists_ratio_bound ν
  refine ⟨b,C,hb,hc,?_⟩
  intro R hR y hy
  obtain ⟨H,hH,hs,he⟩ := prediction_test ν R y
  have hm := h R hR y hy H (hH.mono (shell_subset_box R))
  rw [ratio,abs_div,abs_of_pos (correlation_pos ν y),div_le_iff₀ (correlation_pos ν y)] at hm
  simp only [hs,integral_const,probReal_univ,one_smul,mul_one] at hm
  unfold size
  rw [he]
  simp_rw [mul_comm (spinValue _ _)]
  exact (le_abs_self _).trans hm

end UniqueCFT.Report.Response
end
