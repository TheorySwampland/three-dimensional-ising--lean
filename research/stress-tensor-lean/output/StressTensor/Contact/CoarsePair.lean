module

public import StressTensor.Contact.CoarseUniform
public import StressTensor.Unit.Ratio.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common fixed outer shell for the original cell, its inner cutoff,
and the one-ring template. The outer test and the two smaller tests are
all products of the original signed magnetic windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (Cell Channel)
open StressTensor.Measurement (shear symmetricProbe)
open StressTensor.Agreement (dyadic_sum dyadicCost dyadicCost_pos ceil_radius_le)
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {o : Origin ν}
    {ω δ τ θ h ρ a Z M R B ε : ℝ} {N m n t : ℕ} {j : Channel}
    {w : Fin m → Site → ℝ} {c : Control ν ℓ m R M} {A : Tensor}

theorem coarse_threshold (hh : 0 < h) (ha : 0 < a) (hh' : 2 ≤ h*a⁻¹)
    (hr : 4 * coarseCutoff ω h * h ≤ ρ) :
    2 * (coarse ν ω h A).radius a⁻¹ ≤ (⌈ρ/a⌉₊:ℝ) := by
  have hM : 0 < coarseCutoff ω h := Real.rpow_pos_of_pos hh _
  calc
    _ = 2 * ((coarseSide h a⁻¹:ℝ) * coarseCutoff ω h) := rfl
    _ ≤ 2 * ((2*(h*a⁻¹)) * coarseCutoff ω h) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (coarseSide_bounds hh').2 hM.le) (by norm_num)
    _ = 4 * coarseCutoff ω h * h * a⁻¹ := by ring
    _ ≤ ρ / a := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ _ := Nat.le_ceil _

theorem Sample.channel (p : Sample c a Z n w A) (j : Channel) :
    Sample c a Z n w j.polarization := by
  refine ⟨p.lower,p.upper,p.packet,fun i k => le_trans ?_ c.constant,p.growth⟩
  cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [Channel.polarization,shear,symmetricProbe,Matrix.single_apply]

namespace Origin

def latticeCost (o : Origin ν) (c : Control ν ℓ m R M) :=
  (1 + m * (o.attach c).labelCost) * dyadicCost o.exponent

def coarseCost (o : Origin ν) (c : Control ν ℓ m R M) (θ B : ℝ) :=
  B / c.P * (1 + m * (o.attach c).labelCost) * dyadicCost (o.exponent-θ)

variable (p : Sample (o.attach c) a Z n w A)
include p

theorem lattice_change (j : Channel) (ht : a*t ≤ 1) (hr : a*t ≤ 2*ρ)
    (he : o.latticeCost c * (2*ρ)^o.exponent ≤ ε) :
    |readingCut ν (source ℓ j.polarization) w n 0 -
      readingCut ν (source ℓ j.polarization) w n t| ≤ ε*a^3 := by
  have hη := o.exponent_pos
  have hp := (o.attach c).label_pos
  have ha := p.packet.mesh
  have hd := dyadicCost_pos hη
  let C := (1 + m * (o.attach c).labelCost)
  have hc : 0 < C := by unfold C; positivity
  refine (dyadic_sum (centeredCut ν ℓ j.polarization w n) ha
    (show 0 ≤ C * a^3 by positivity) hη (fun _ => (p.channel j).increment) t ht).trans ?_
  calc
    _ = o.latticeCost c * (a*t)^o.exponent * a^3 := by unfold latticeCost C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hr hη.le) (by unfold latticeCost; positivity)).trans he)
        (by positivity)

theorem coarse_change (hθ : θ < o.exponent) (hc : ControlledAt ν (coarse ν ω h j.polarization) θ B a⁻¹)
    (hB : 0 < B) (hl : 2 * (coarse ν ω h j.polarization).radius a⁻¹ ≤ (t:ℝ))
    (ht : a*t ≤ 1) (hr : a*t ≤ 2*ρ)
    (he : o.coarseCost c θ B * (2*ρ)^(o.exponent-θ) ≤ ε) :
    |readingCut ν ((coarse ν ω h j.polarization).value a⁻¹) w n 0 -
      readingCut ν ((coarse ν ω h j.polarization).value a⁻¹) w n t| ≤ ε*a^3 := by
  have hη := sub_pos.mpr hθ
  have hp := (o.attach c).label_pos
  have ha := p.packet.mesh
  have hd := dyadicCost_pos hη
  have hP := c.Ppos
  refine (o.remove p hc (coarse_character ν ω h j _) hB hθ hl ht).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hr hη.le) (by positivity)).trans he) (by positivity)

theorem coarse_exterior (hh : 0 < h) (ha : 2 ≤ h*a⁻¹)
    (hr : 4 * coarseCutoff ω h * h ≤ ρ) (hp : 0 < ρ) (hρ : 1 ≤ ρ/2*a⁻¹)
    (he : a⁻¹^3 * ‖(coarse ν ω h j.polarization).exterior ν a⁻¹ (ρ/2*a⁻¹) -
      Mirror.forecast ν ((template_cubic ℓ).local_contract j.polarization) (ρ/2*a⁻¹)‖ *
        (o.attach c).product 1 ≤ ε) :
    |readingCut ν ((coarse ν ω h j.polarization).value a⁻¹) w n ⌈ρ/a⌉₊ -
      readingCut ν (source ℓ j.polarization) w n ⌈ρ/a⌉₊| ≤ ε*a^3 := by
  have ha' := p.packet.mesh
  have hi : (coarse ν ω h j.polarization).radius a⁻¹ ≤ ρ/2*a⁻¹ := by
    have hm : 0 < coarseCutoff ω h := Real.rpow_pos_of_pos hh _
    calc
      _ ≤ 2*(h*a⁻¹) * coarseCutoff ω h :=
        mul_le_mul_of_nonneg_right (coarseSide_bounds ha).2 hm.le
      _ = (4 * coarseCutoff ω h * h)/2*a⁻¹ := by ring
      _ ≤ _ := by gcongr
  have ht' : ⌊ρ/2 * a⁻¹⌋₊ < ⌈ρ/a⌉₊ := by
    have hx : (⌊ρ/2 * a⁻¹⌋₊:ℝ) < (⌈ρ/a⌉₊:ℝ) := by
      refine lt_of_le_of_lt (Nat.floor_le (by positivity)) (lt_of_lt_of_le ?_ (Nat.le_ceil _))
      rw [div_eq_mul_inv ρ a]
      exact mul_lt_mul_of_pos_right (by linarith only [hp]) (by positivity)
    exact_mod_cast hx
  refine (p.exterior_pair ((coarse ν ω h j.polarization).support a⁻¹)
    ((template_cubic ℓ).local_contract j.polarization) ((Cell.inside_box _).mono hi)
      (Cell.inside_one.mono hρ) ht').trans ?_
  rw [mul_comm ε,← div_le_iff₀' (by positivity : 0 < a^3),div_eq_mul_inv,
    mul_comm _ (a^3)⁻¹,← inv_pow,← mul_assoc]
  exact he

end Origin
end StressTensor.Contact
end
