module

public import StressTensor.IsingIII.RealTime.Band.Commute
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Module

/-! After factoring out the lower endpoint phase, all time derivatives
have norm bounded by the original projected vector. A unit chord estimate
on the spectral interval controls the first derivative. The projected
subspace is invariant, so this estimate iterates with no further loss. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

variable {c : ℝ}

def rotation (c t : ℝ) := Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))

def wave (U : OneParameterUnitaryGroup E) (c : ℝ) (x : E) (t : ℝ) :=
  rotation c t • U.U (-t) x

def center (U : OneParameterUnitaryGroup E) (c : ℝ) (x : E) :=
  Complex.I • ((c : ℂ) • x - energy U x)

theorem rotation_norm (c t : ℝ) : ‖rotation c t‖ = 1 := by
  rw [rotation, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

theorem wave_zero (U : OneParameterUnitaryGroup E) (c : ℝ) (x : E) :
    wave U c x 0 = x := by
  simp [wave, rotation, U.zero]

theorem wave_norm (U : OneParameterUnitaryGroup E) (c : ℝ) (x : E) (t : ℝ) :
    ‖wave U c x t‖ = ‖x‖ := by
  rw [wave, norm_smul, rotation_norm, one_mul, norm_group]

theorem wave_mem (hx : x ∈ space U n) (c t : ℝ) : wave U c x t ∈ space U n :=
  (space U n).smul_mem _ (map_space (time_time U (-t)) hx)

theorem center_mem (hU : PositiveSpectrum U) (hx : x ∈ space U n) (c : ℝ) :
    center U c x ∈ space U n :=
  (space U n).smul_mem _ ((space U n).sub_mem ((space U n).smul_mem _ hx)
    (energy_mem hU hx))

theorem wave_smooth (hU : PositiveSpectrum U) (hx : x ∈ space U n) (c : ℝ) :
    ContDiff ℝ ∞ (wave U c x) := by
  have hr : ContDiff ℝ ∞ (rotation c) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact hr.smul ((smooth hU hx).comp (contDiff_id.neg))

theorem rotation_deriv (c t : ℝ) :
    HasDerivAt (rotation c) (rotation c t * (Complex.I * (c : ℂ))) t := by
  simpa [rotation] using!
    ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (c : ℂ))).cexp

theorem wave_deriv (hU : PositiveSpectrum U) (hx : x ∈ space U n) (c t : ℝ) :
    HasDerivAt (wave U c x) (wave U c (center U c x) t) t := by
  have hd : HasDerivAt (fun r => U.U (-r) x)
      (-(Complex.I • U.U (-t) (energy U x))) t := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (hasDerivAt_energy_at U (smooth hU hx).mem (-t)).scomp t (hasDerivAt_id' t).neg
  have he : wave U c (center U c x) t =
      rotation c t • (-(Complex.I • U.U (-t) (energy U x))) +
        (rotation c t * (Complex.I * (c : ℂ))) • U.U (-t) x := by
    simp only [wave, center, map_smul, map_sub]
    module
  rw [he]
  exact (rotation_deriv c t).smul hd

theorem scalar_chord (c p t : ℝ) (h : |c - angular p| ≤ 1) :
    ‖rotation c t * phase ((-t : ℝ) : ℂ) p - 1‖ ≤ ‖t‖ := by
  have he : rotation c t * phase ((-t : ℝ) : ℂ) p =
      Complex.exp (Complex.I * (((c-angular p)*t : ℝ) : ℂ)) := by
    rw [rotation, phase, ← Complex.exp_add]
    congr 1
    unfold frequency angular
    push_cast
    ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul, Real.norm_eq_abs (c-angular p)]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem wave_sub (hU : PositiveSpectrum U) (hx : x ∈ space U n)
    (hl : (n : ℝ) ≤ c) (hr : c ≤ (n : ℝ) + 1) (t : ℝ) :
    ‖wave U c x t - x‖ ≤ ‖t‖ * ‖x‖ := by
  let q := rotation c t • twist (mask n) (mask_compact n) ((-t : ℝ) : ℂ) - mask n
  have he : packet U q x = wave U c x t - x := by
    unfold q
    rw [map_sub, map_smul, sub_apply, smul_apply,
      packet_twist_real, mask_fixed hU hx]
    rfl
  rw [← he]
  apply norm_packet hU hx (norm_nonneg _)
  intro p hp hb
  have hp' : 0 ≤ p :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg n).trans hp) Real.two_pi_pos
  simp only [q, sub_apply, smul_apply, smul_eq_mul, twist_apply, mask_one hp' hb, mul_one]
  exact scalar_chord c p t (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The centered generator costs at most one unit of energy, also at either endpoint. -/
theorem center_norm (hU : PositiveSpectrum U) (hx : x ∈ space U n)
    (hl : (n : ℝ) ≤ c) (hr : c ≤ (n : ℝ) + 1) : ‖center U c x‖ ≤ ‖x‖ := by
  have hd := norm_deriv_le_of_lip' (f := wave U c x) (x₀ := (0 : ℝ)) (norm_nonneg x)
    (Eventually.of_forall fun t => by
      rw [wave_zero, sub_zero, mul_comm]
      exact wave_sub hU hx hl hr t)
  rwa [(wave_deriv hU hx c 0).deriv, wave_zero] at hd

theorem center_bound (hU : PositiveSpectrum U) (hx : x ∈ space U n)
    (hl : (n : ℝ) ≤ c) (hr : c ≤ (n : ℝ) + 1) :
    ‖(c : ℂ) • x - energy U x‖ ≤ ‖x‖ := by
  simpa only [center, norm_smul, Complex.norm_I, one_mul] using center_norm hU hx hl hr

theorem wave_iterated (hU : PositiveSpectrum U) (hx : x ∈ space U n) (c : ℝ) (k : ℕ) :
    iteratedDeriv k (wave U c x) = wave U c ((center U c)^[k] x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      show deriv (wave U c x) = wave U c (center U c x) from
        funext fun t => (wave_deriv hU hx c t).deriv]
    exact ih (center_mem hU hx c)

theorem center_iterate (hU : PositiveSpectrum U) (hx : x ∈ space U n)
    (hl : (n : ℝ) ≤ c) (hr : c ≤ (n : ℝ) + 1) (k : ℕ) :
    (center U c)^[k] x ∈ space U n ∧ ‖(center U c)^[k] x‖ ≤ ‖x‖ := by
  induction k with
  | zero => exact ⟨hx, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨center_mem hU ih.1 c, (center_norm hU ih.1 hl hr).trans ih.2⟩

/-- Real-time translation of the projected vector with its lower endpoint phase removed. -/
def V (U : OneParameterUnitaryGroup E) (n : ℕ) (x : E) (t : ℝ) :=
  Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) • U.U (-t) (proj U n x)

theorem V_eq (U : OneParameterUnitaryGroup E) (n : ℕ) (x : E) :
    V U n x = wave U (n : ℝ) (proj U n x) := by
  ext t
  simp only [V, wave, rotation, Complex.ofReal_natCast]

theorem smooth_V (hU : PositiveSpectrum U) (n : ℕ) (x : E) : ContDiff ℝ ∞ (V U n x) := by
  rw [V_eq]
  exact wave_smooth hU (proj_mem U n x) _

theorem iteratedDeriv_V_mem (hU : PositiveSpectrum U) (n : ℕ) (x : E) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (V U n x) t ∈ space U n := by
  rw [V_eq, wave_iterated hU (proj_mem U n x)]
  exact wave_mem (center_iterate hU (proj_mem U n x) le_rfl (by linarith) k).1 _ _

theorem norm_iteratedDeriv_V (hU : PositiveSpectrum U) (n : ℕ) (x : E) (k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k (V U n x) t‖ ≤ ‖proj U n x‖ := by
  rw [V_eq, wave_iterated hU (proj_mem U n x), wave_norm]
  exact (center_iterate hU (proj_mem U n x) le_rfl (by linarith) k).2

end StressTensor.IsingIII.RealTime.Band
end
